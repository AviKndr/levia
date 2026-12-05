// SPDX-License-Identifier: Apache-2.0
//! Verified VirtIO-snd wire codecs, aarch64 ALSA PCM/CTL/Timer UAPI layouts,
//! `snd_pcm_hw_params` interval/mask refinement, and DMA ring-buffer state.
extern crate alloc;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

// VirtIO sound device PCI & virtqueue topology (`include/uapi/linux/virtio_snd.h`).
pub const VIRTIO_PCI_DEVICE_SND: u16 = 0x1059;
pub const VIRTIO_SND_VQ_CONTROL: u16 = 0;
pub const VIRTIO_SND_VQ_EVENT: u16 = 1;
pub const VIRTIO_SND_VQ_TX: u16 = 2;
pub const VIRTIO_SND_VQ_RX: u16 = 3;

pub const VIRTIO_SND_D_OUTPUT: u8 = 0;
pub const VIRTIO_SND_D_INPUT: u8 = 1;

// Control request & response codes.
pub const VIRTIO_SND_R_PCM_INFO: u32 = 0x0100;
pub const VIRTIO_SND_R_PCM_SET_PARAMS: u32 = 0x0101;
pub const VIRTIO_SND_R_PCM_PREPARE: u32 = 0x0102;
pub const VIRTIO_SND_R_PCM_RELEASE: u32 = 0x0103;
pub const VIRTIO_SND_R_PCM_START: u32 = 0x0104;
pub const VIRTIO_SND_R_PCM_STOP: u32 = 0x0105;

pub const VIRTIO_SND_S_OK: u32 = 0x8000;
pub const VIRTIO_SND_S_BAD_MSG: u32 = 0x8001;
pub const VIRTIO_SND_S_NOT_SUPP: u32 = 0x8002;
pub const VIRTIO_SND_S_IO_ERR: u32 = 0x8003;

// VirtIO-snd wire formats & rates.
pub const VIRTIO_SND_PCM_FMT_U8: u8 = 4;
pub const VIRTIO_SND_PCM_FMT_S16: u8 = 5;
pub const VIRTIO_SND_PCM_FMT_S24: u8 = 15;
pub const VIRTIO_SND_PCM_FMT_S32: u8 = 17;
pub const VIRTIO_SND_PCM_FMT_FLOAT: u8 = 19;

pub const VIRTIO_SND_PCM_INFO_SIZE: usize = 32;
pub const VIRTIO_SND_MAX_PERIOD_BYTES: u32 = 65_536;
pub const VIRTIO_SND_MIN_PERIOD_BYTES: u32 = 64;
pub const VIRTIO_SND_MAX_BUFFER_BYTES: u32 = 262_144;
pub const VIRTIO_SND_MIN_PERIODS: u32 = 2;
pub const VIRTIO_SND_MAX_PERIODS: u32 = 16;

// ALSA UAPI versions (`include/uapi/sound/asound.h`).
pub const SNDRV_PCM_VERSION: u32 = 0x0002_0012;
pub const SNDRV_CTL_VERSION: u32 = 0x0002_0009;
pub const SNDRV_TIMER_VERSION: u32 = 0x0002_0008;

// Stream directions & access/format/subformat identifiers.
pub const SNDRV_PCM_STREAM_PLAYBACK: i32 = 0;
pub const SNDRV_PCM_STREAM_CAPTURE: i32 = 1;

pub const SNDRV_PCM_ACCESS_MMAP_INTERLEAVED: u32 = 0;
pub const SNDRV_PCM_ACCESS_RW_INTERLEAVED: u32 = 3;

pub const SNDRV_PCM_FORMAT_U8: u32 = 1;
pub const SNDRV_PCM_FORMAT_S16_LE: u32 = 2;
pub const SNDRV_PCM_FORMAT_S24_LE: u32 = 6;
pub const SNDRV_PCM_FORMAT_S32_LE: u32 = 10;
pub const SNDRV_PCM_FORMAT_FLOAT_LE: u32 = 14;

pub const SNDRV_PCM_SUBFORMAT_STD: u32 = 0;

pub const SNDRV_PCM_INFO_MMAP: u32 = 0x0000_0001;
pub const SNDRV_PCM_INFO_MMAP_VALID: u32 = 0x0000_0002;
pub const SNDRV_PCM_INFO_NO_PERIOD_WAKEUP: u32 = 0x0000_0080;
pub const SNDRV_PCM_INFO_INTERLEAVED: u32 = 0x0000_0100;
pub const SNDRV_PCM_INFO_BLOCK_TRANSFER: u32 = 0x0001_0000;
pub const SNDRV_PCM_INFO_RESUME: u32 = 0x0004_0000;
pub const SNDRV_PCM_INFO_PAUSE: u32 = 0x0008_0000;
pub const SNDRV_PCM_INFO_FLAGS: u32 = SNDRV_PCM_INFO_MMAP
    | SNDRV_PCM_INFO_MMAP_VALID
    | SNDRV_PCM_INFO_NO_PERIOD_WAKEUP
    | SNDRV_PCM_INFO_INTERLEAVED
    | SNDRV_PCM_INFO_BLOCK_TRANSFER
    | SNDRV_PCM_INFO_RESUME
    | SNDRV_PCM_INFO_PAUSE;

pub const SNDRV_PCM_STATE_OPEN: u32 = 0;
pub const SNDRV_PCM_STATE_SETUP: u32 = 1;
pub const SNDRV_PCM_STATE_PREPARED: u32 = 2;
pub const SNDRV_PCM_STATE_RUNNING: u32 = 3;
pub const SNDRV_PCM_STATE_XRUN: u32 = 4;
pub const SNDRV_PCM_STATE_DRAINING: u32 = 5;
pub const SNDRV_PCM_STATE_PAUSED: u32 = 6;

pub const SNDRV_PCM_SYNC_PTR_HWSYNC: u32 = 1;
pub const SNDRV_PCM_SYNC_PTR_APPL: u32 = 2;
pub const SNDRV_PCM_SYNC_PTR_AVAIL_MIN: u32 = 4;

pub const SNDRV_PCM_MMAP_OFFSET_DATA: u64 = 0x0;
pub const SNDRV_PCM_MMAP_OFFSET_STATUS: u64 = 0x8000_0000;
pub const SNDRV_PCM_MMAP_OFFSET_CONTROL: u64 = 0x8100_0000;
pub const SNDRV_PCM_MMAP_OFFSET_STATUS_THRESHOLD: u64 = 0x8000_0000;

// Exact aarch64-linux-gnu ioctl numbers.
pub const SNDRV_PCM_IOCTL_PVERSION: u32 = 0x8004_4100;
pub const SNDRV_PCM_IOCTL_INFO: u32 = 0x8120_4101;
pub const SNDRV_PCM_IOCTL_TSTAMP: u32 = 0x4004_4102;
pub const SNDRV_PCM_IOCTL_TTSTAMP: u32 = 0x4004_4103;
pub const SNDRV_PCM_IOCTL_USER_PVERSION: u32 = 0x4004_4104;
pub const SNDRV_PCM_IOCTL_HW_REFINE: u32 = 0xc260_4110;
pub const SNDRV_PCM_IOCTL_HW_PARAMS: u32 = 0xc260_4111;
pub const SNDRV_PCM_IOCTL_HW_FREE: u32 = 0x0000_4112;
pub const SNDRV_PCM_IOCTL_SW_PARAMS: u32 = 0xc088_4113;
pub const SNDRV_PCM_IOCTL_STATUS: u32 = 0x8098_4120;
pub const SNDRV_PCM_IOCTL_DELAY: u32 = 0x8008_4121;
pub const SNDRV_PCM_IOCTL_HWSYNC: u32 = 0x0000_4122;
pub const SNDRV_PCM_IOCTL_SYNC_PTR: u32 = 0xc088_4123;
pub const SNDRV_PCM_IOCTL_STATUS_EXT: u32 = 0xc098_4124;
pub const SNDRV_PCM_IOCTL_CHANNEL_INFO: u32 = 0x8018_4132;
pub const SNDRV_PCM_IOCTL_PREPARE: u32 = 0x0000_4140;
pub const SNDRV_PCM_IOCTL_RESET: u32 = 0x0000_4141;
pub const SNDRV_PCM_IOCTL_START: u32 = 0x0000_4142;
pub const SNDRV_PCM_IOCTL_DROP: u32 = 0x0000_4143;
pub const SNDRV_PCM_IOCTL_DRAIN: u32 = 0x0000_4144;
pub const SNDRV_PCM_IOCTL_PAUSE: u32 = 0x4004_4145;
pub const SNDRV_PCM_IOCTL_REWIND: u32 = 0x4008_4146;
pub const SNDRV_PCM_IOCTL_RESUME: u32 = 0x0000_4147;
pub const SNDRV_PCM_IOCTL_XRUN: u32 = 0x0000_4148;
pub const SNDRV_PCM_IOCTL_FORWARD: u32 = 0x4008_4149;
pub const SNDRV_PCM_IOCTL_WRITEI_FRAMES: u32 = 0x4018_4150;
pub const SNDRV_PCM_IOCTL_READI_FRAMES: u32 = 0x8018_4151;

pub const SNDRV_CTL_IOCTL_PVERSION: u32 = 0x8004_5500;
pub const SNDRV_CTL_IOCTL_CARD_INFO: u32 = 0x8178_5501;
pub const SNDRV_CTL_IOCTL_ELEM_LIST: u32 = 0xc050_5510;
pub const SNDRV_CTL_IOCTL_ELEM_INFO: u32 = 0xc110_5511;
pub const SNDRV_CTL_IOCTL_ELEM_READ: u32 = 0xc4c8_5512;
pub const SNDRV_CTL_IOCTL_ELEM_WRITE: u32 = 0xc4c8_5513;
pub const SNDRV_CTL_IOCTL_SUBSCRIBE_EVENTS: u32 = 0xc004_5516;
pub const SNDRV_CTL_IOCTL_HWDEP_NEXT_DEVICE: u32 = 0xc004_5520;
pub const SNDRV_CTL_IOCTL_PCM_NEXT_DEVICE: u32 = 0x8004_5530;
pub const SNDRV_CTL_IOCTL_PCM_INFO: u32 = 0xc120_5531;
pub const SNDRV_CTL_IOCTL_PCM_PREFER_SUBDEVICE: u32 = 0x4004_5532;
pub const SNDRV_CTL_IOCTL_RAWMIDI_NEXT_DEVICE: u32 = 0xc004_5540;

pub const SNDRV_TIMER_IOCTL_PVERSION: u32 = 0x8004_5400;
pub const SNDRV_TIMER_IOCTL_NEXT_DEVICE: u32 = 0xc014_5401;
pub const SNDRV_TIMER_IOCTL_GINFO: u32 = 0xc0f8_5403;
pub const SNDRV_TIMER_IOCTL_SELECT: u32 = 0x4034_5410;
pub const SNDRV_TIMER_IOCTL_INFO: u32 = 0x80e8_5411;
pub const SNDRV_TIMER_IOCTL_PARAMS: u32 = 0x4050_5412;
pub const SNDRV_TIMER_IOCTL_STATUS: u32 = 0x8060_5414;
pub const SNDRV_TIMER_IOCTL_START: u32 = 0x0000_54a0;
pub const SNDRV_TIMER_IOCTL_STOP: u32 = 0x0000_54a1;

// Struct byte sizes on aarch64-linux-gnu.
pub const PCM_INFO_SIZE: usize = 288;
pub const PCM_HW_PARAMS_SIZE: usize = 608;
pub const PCM_SW_PARAMS_SIZE: usize = 136;
pub const PCM_STATUS_SIZE: usize = 152;
pub const PCM_SYNC_PTR_SIZE: usize = 136;
pub const PCM_CHANNEL_INFO_SIZE: usize = 24;
pub const PCM_XFERI_SIZE: usize = 24;
pub const CTL_CARD_INFO_SIZE: usize = 376;
pub const CTL_ELEM_LIST_SIZE: usize = 80;
pub const CTL_ELEM_INFO_SIZE: usize = 272;
pub const CTL_ELEM_VALUE_SIZE: usize = 1224;
pub const TIMER_ID_SIZE: usize = 20;
pub const TIMER_GINFO_SIZE: usize = 248;
pub const TIMER_SELECT_SIZE: usize = 52;
pub const TIMER_INFO_SIZE: usize = 232;
pub const TIMER_PARAMS_SIZE: usize = 80;
pub const TIMER_STATUS_SIZE: usize = 96;

pub const HW_PARAM_ACCESS: usize = 0;
pub const HW_PARAM_FORMAT: usize = 1;
pub const HW_PARAM_SUBFORMAT: usize = 2;

pub const HW_INTERVAL_SAMPLE_BITS: usize = 0;
pub const HW_INTERVAL_FRAME_BITS: usize = 1;
pub const HW_INTERVAL_CHANNELS: usize = 2;
pub const HW_INTERVAL_RATE: usize = 3;
pub const HW_INTERVAL_PERIOD_TIME: usize = 4;
pub const HW_INTERVAL_PERIOD_SIZE: usize = 5;
pub const HW_INTERVAL_PERIOD_BYTES: usize = 6;
pub const HW_INTERVAL_PERIODS: usize = 7;
pub const HW_INTERVAL_BUFFER_TIME: usize = 8;
pub const HW_INTERVAL_BUFFER_SIZE: usize = 9;
pub const HW_INTERVAL_BUFFER_BYTES: usize = 10;
pub const HW_INTERVAL_TICK_TIME: usize = 11;

pub const HW_MASKS_OFF: usize = 4;
pub const HW_INTERVALS_OFF: usize = 260;
pub const HW_RMASK_OFF: usize = 512;
pub const HW_CMASK_OFF: usize = 516;
pub const HW_INFO_OFF: usize = 520;
pub const HW_MSBITS_OFF: usize = 524;
pub const HW_RATE_NUM_OFF: usize = 528;
pub const HW_RATE_DEN_OFF: usize = 532;
pub const HW_FIFO_SIZE_OFF: usize = 536;

pub fn snd_r32(b: &[u8], o: usize) -> (v: u32)
    requires
        o + 4usize <= b@.len(),
{
    (b[o] as u32)
        | ((b[o + 1] as u32) << 8)
        | ((b[o + 2] as u32) << 16)
        | ((b[o + 3] as u32) << 24)
}

pub fn snd_r64(b: &[u8], o: usize) -> (v: u64)
    requires
        o + 8usize <= b@.len(),
{
    let _len = b.len();
    (snd_r32(b, o) as u64) | ((snd_r32(b, o + 4) as u64) << 32u64)
}

pub fn snd_w32(b: &mut [u8], o: usize, v: u32)
    requires
        o + 4usize <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
{
    proof {
        assert(
            (v & 0xffu32) <= 255u32
                && ((v >> 8u32) & 0xffu32) <= 255u32
                && ((v >> 16u32) & 0xffu32) <= 255u32
                && ((v >> 24u32) & 0xffu32) <= 255u32
        ) by (bit_vector);
    }
    b[o] = (v & 0xff) as u8;
    b[o + 1] = ((v >> 8) & 0xff) as u8;
    b[o + 2] = ((v >> 16) & 0xff) as u8;
    b[o + 3] = ((v >> 24) & 0xff) as u8;
}

pub fn snd_w64(b: &mut [u8], o: usize, v: u64)
    requires
        o + 8usize <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
{
    let _len = b.len();
    proof {
        assert(
            (v & 0xffff_ffffu64) <= 0xffff_ffffu64
                && ((v >> 32u64) & 0xffff_ffffu64) <= 0xffff_ffffu64
        ) by (bit_vector);
    }
    snd_w32(b, o, (v & 0xffff_ffffu64) as u32);
    snd_w32(b, o + 4, ((v >> 32u64) & 0xffff_ffffu64) as u32);
}

pub fn snd_w_cstr(b: &mut [u8], o: usize, cap: usize, s: &[u8])
    requires
        o + cap <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
{
    let _len = b.len();
    let slen = s.len();
    let mut i: usize = 0;
    while i < cap
        invariant
            0 <= i <= cap,
            o + cap <= b@.len(),
            b@.len() == old(b)@.len(),
            b@.len() <= usize::MAX,
            slen == s@.len(),
        decreases cap - i,
    {
        let byte = if i < slen && i + 1 < cap { s[i] } else { 0u8 };
        b[o + i] = byte;
        i += 1;
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VirtioPcmInfo {
    pub stream_id: u32,
    pub features: u32,
    pub formats: u64,
    pub rates: u64,
    pub direction: u8,
    pub channels_min: u8,
    pub channels_max: u8,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ChosenPcmParams {
    pub access: u32,
    pub alsa_format: u32,
    pub virtio_format: u8,
    pub sample_bits: u32,
    pub msbits: u32,
    pub frame_bits: u32,
    pub frame_bytes: u32,
    pub channels: u32,
    pub rate: u32,
    pub virtio_rate: u8,
    pub period_frames: u32,
    pub period_bytes: u32,
    pub periods: u32,
    pub buffer_frames: u32,
    pub buffer_bytes: u32,
}

impl ChosenPcmParams {
    pub const fn default_pcm() -> Self {
        ChosenPcmParams {
            access: SNDRV_PCM_ACCESS_RW_INTERLEAVED,
            alsa_format: SNDRV_PCM_FORMAT_S16_LE,
            virtio_format: VIRTIO_SND_PCM_FMT_S16,
            sample_bits: 16,
            msbits: 16,
            frame_bits: 32,
            frame_bytes: 4,
            channels: 2,
            rate: 48000,
            virtio_rate: 7,
            period_frames: 1024,
            period_bytes: 4096,
            periods: 4,
            buffer_frames: 4096,
            buffer_bytes: 16384,
        }
    }
}

pub fn encode_query_info(code: u32, start_id: u32, count: u32, size: u32) -> (req: [u8; 16])
    ensures
        req@.len() == 16usize,
{
    let mut req = [0u8; 16];
    snd_w32(&mut req, 0, code);
    snd_w32(&mut req, 4, start_id);
    snd_w32(&mut req, 8, count);
    snd_w32(&mut req, 12, size);
    req
}

pub fn encode_pcm_hdr(code: u32, stream_id: u32) -> (req: [u8; 8])
    ensures
        req@.len() == 8usize,
{
    let mut req = [0u8; 8];
    snd_w32(&mut req, 0, code);
    snd_w32(&mut req, 4, stream_id);
    req
}

pub fn encode_pcm_set_params(
    stream_id: u32,
    buffer_bytes: u32,
    period_bytes: u32,
    features: u32,
    channels: u8,
    format: u8,
    rate: u8,
) -> (req: [u8; 24])
    ensures
        req@.len() == 24usize,
{
    let mut req = [0u8; 24];
    snd_w32(&mut req, 0, VIRTIO_SND_R_PCM_SET_PARAMS);
    snd_w32(&mut req, 4, stream_id);
    snd_w32(&mut req, 8, buffer_bytes);
    snd_w32(&mut req, 12, period_bytes);
    snd_w32(&mut req, 16, features);
    req[20] = channels;
    req[21] = format;
    req[22] = rate;
    req[23] = 0;
    req
}

pub fn parse_pcm_info(buf: &[u8], off: usize, stream_id: u32) -> VirtioPcmInfo
    requires
        off + VIRTIO_SND_INFO_MIN <= buf@.len(),
{
    let _len = buf.len();
    let features = snd_r32(buf, off + 4);
    let mut formats = snd_r64(buf, off + 8);
    let mut rates = snd_r64(buf, off + 16);
    let direction = buf[off + 24];
    let raw_cmin = buf[off + 25];
    let raw_cmax = buf[off + 26];
    let channels_min = if raw_cmin == 0 { 1u8 } else { raw_cmin };
    let channels_max = if raw_cmax < channels_min { channels_min } else { raw_cmax };
    if virtio_formats_to_alsa_mask(formats) == 0 {
        formats = 1u64 << (VIRTIO_SND_PCM_FMT_S16 as u64);
    }
    if (rates & 0x1fffu64) == 0 {
        rates = 1u64 << 7u64;
    }
    VirtioPcmInfo {
        stream_id,
        features,
        formats,
        rates,
        direction,
        channels_min,
        channels_max,
    }
}

pub const VIRTIO_SND_INFO_MIN: usize = 32;

pub fn encode_pcm_xfer(stream_id: u32) -> (req: [u8; 4])
    ensures
        req@.len() == 4usize,
{
    let mut req = [0u8; 4];
    snd_w32(&mut req, 0, stream_id);
    req
}

pub fn parse_pcm_status(resp: &[u8]) -> Result<(u32, u32), i32>
    requires
        resp@.len() >= 8usize,
{
    let st = snd_r32(resp, 0);
    let lat = snd_r32(resp, 4);
    if st == VIRTIO_SND_S_OK {
        Ok((st, lat))
    } else if st == VIRTIO_SND_S_NOT_SUPP {
        Err(EOPNOTSUPP)
    } else if st == VIRTIO_SND_S_BAD_MSG {
        Err(EINVAL)
    } else {
        Err(EIO)
    }
}

pub const fn virtio_status_to_errno(code: u32) -> i32 {
    if code == VIRTIO_SND_S_NOT_SUPP {
        EOPNOTSUPP
    } else if code == VIRTIO_SND_S_BAD_MSG {
        EINVAL
    } else {
        EIO
    }
}

pub const fn virtio_fmt_to_alsa(vf: u8) -> Option<u32> {
    match vf {
        VIRTIO_SND_PCM_FMT_U8 => Some(SNDRV_PCM_FORMAT_U8),
        VIRTIO_SND_PCM_FMT_S16 => Some(SNDRV_PCM_FORMAT_S16_LE),
        VIRTIO_SND_PCM_FMT_S24 => Some(SNDRV_PCM_FORMAT_S24_LE),
        VIRTIO_SND_PCM_FMT_S32 => Some(SNDRV_PCM_FORMAT_S32_LE),
        VIRTIO_SND_PCM_FMT_FLOAT => Some(SNDRV_PCM_FORMAT_FLOAT_LE),
        _ => None,
    }
}

pub const fn alsa_fmt_to_virtio(af: u32) -> Option<u8> {
    match af {
        SNDRV_PCM_FORMAT_U8 => Some(VIRTIO_SND_PCM_FMT_U8),
        SNDRV_PCM_FORMAT_S16_LE => Some(VIRTIO_SND_PCM_FMT_S16),
        SNDRV_PCM_FORMAT_S24_LE => Some(VIRTIO_SND_PCM_FMT_S24),
        SNDRV_PCM_FORMAT_S32_LE => Some(VIRTIO_SND_PCM_FMT_S32),
        SNDRV_PCM_FORMAT_FLOAT_LE => Some(VIRTIO_SND_PCM_FMT_FLOAT),
        _ => None,
    }
}

pub const fn alsa_fmt_bytes(af: u32) -> (b: u32)
    ensures
        b >= 1u32 && b <= 4u32,
{
    match af {
        SNDRV_PCM_FORMAT_U8 => 1,
        SNDRV_PCM_FORMAT_S16_LE => 2,
        SNDRV_PCM_FORMAT_S24_LE => 4,
        SNDRV_PCM_FORMAT_S32_LE => 4,
        SNDRV_PCM_FORMAT_FLOAT_LE => 4,
        _ => 2,
    }
}

pub const fn alsa_fmt_msbits(af: u32) -> u32 {
    match af {
        SNDRV_PCM_FORMAT_U8 => 8,
        SNDRV_PCM_FORMAT_S16_LE => 16,
        SNDRV_PCM_FORMAT_S24_LE => 24,
        SNDRV_PCM_FORMAT_S32_LE => 32,
        SNDRV_PCM_FORMAT_FLOAT_LE => 32,
        _ => 16,
    }
}

pub fn virtio_formats_to_alsa_mask(v_formats: u64) -> u32 {
    let vfs: [u8; 5] = [
        VIRTIO_SND_PCM_FMT_U8,
        VIRTIO_SND_PCM_FMT_S16,
        VIRTIO_SND_PCM_FMT_S24,
        VIRTIO_SND_PCM_FMT_S32,
        VIRTIO_SND_PCM_FMT_FLOAT,
    ];
    let mut m: u32 = 0;
    let mut i: usize = 0;
    while i < 5
        invariant
            0 <= i <= 5usize,
        decreases 5usize - i,
    {
        let vf = vfs[i];
        if (vf as u64) < 64 && (v_formats & (1u64 << (vf as u64))) != 0 {
            if let Some(af) = virtio_fmt_to_alsa(vf) {
                if af < 32 {
                    m |= 1u32 << af;
                }
            }
        }
        i += 1;
    }
    m
}

pub const fn virtio_rate_bit_to_hz(bit: u32) -> u32 {
    match bit {
        0 => 5512,
        1 => 8000,
        2 => 11025,
        3 => 16000,
        4 => 22050,
        5 => 32000,
        6 => 44100,
        7 => 48000,
        8 => 64000,
        9 => 88200,
        10 => 96000,
        11 => 176400,
        12 => 192000,
        _ => 0,
    }
}

pub const fn hz_to_virtio_rate(hz: u32) -> Option<u8> {
    match hz {
        5512 => Some(0),
        8000 => Some(1),
        11025 => Some(2),
        16000 => Some(3),
        22050 => Some(4),
        32000 => Some(5),
        44100 => Some(6),
        48000 => Some(7),
        64000 => Some(8),
        88200 => Some(9),
        96000 => Some(10),
        176400 => Some(11),
        192000 => Some(12),
        _ => None,
    }
}

fn rate_bounds_in_mask(rates_mask: u64, lo: u32, hi: u32) -> (res: Option<(u32, u32)>)
    ensures
        res.is_some() ==> ({
            let (rlo, rhi) = res.unwrap();
            rlo >= lo && rhi <= hi && rlo <= rhi && rlo >= 5512u32 && rhi <= 192_000u32
        }),
{
    let mut found = false;
    let mut min_r = 0u32;
    let mut max_r = 0u32;
    let mut idx: u32 = 0;
    while idx < 13
        invariant
            0 <= idx <= 13u32,
            found ==> (min_r >= lo && max_r <= hi && min_r <= max_r && min_r >= 5512u32 && max_r <= 192_000u32),
        decreases 13u32 - idx,
    {
        if (rates_mask & (1u64 << (idx as u64))) != 0 {
            let hz = virtio_rate_bit_to_hz(idx);
            if hz >= lo && hz <= hi && hz >= 5512 && hz <= 192_000 {
                if !found {
                    found = true;
                    min_r = hz;
                    max_r = hz;
                } else {
                    if hz < min_r {
                        min_r = hz;
                    }
                    if hz > max_r {
                        max_r = hz;
                    }
                }
            }
        }
        idx += 1;
    }
    if found {
        Some((min_r, max_r))
    } else {
        None
    }
}

fn ceil_div_u64(num: u64, den: u64) -> (q: u64)
    requires
        den > 0u64,
    ensures
        den == 1u64 ==> q == num,
        q <= num,
        q >= num / den,
{
    let q = num / den;
    let r = num % den;
    proof {
        assert(den == 1u64 ==> r == 0u64 && q == num) by (nonlinear_arith)
            requires den > 0u64, q == num / den, r == num % den;
        assert(r != 0u64 ==> den >= 2u64 && q <= num / 2u64 && q < num) by (nonlinear_arith)
            requires den > 0u64, q == num / den, r == num % den;
    }
    if r != 0 { q + 1 } else { q }
}

fn clamp_u64_to_u32(v: u64) -> (res: u32)
    ensures
        v <= (u32::MAX as u64) ==> (res as u64) == v,
        v > (u32::MAX as u64) ==> res == u32::MAX,
{
    if v > u32::MAX as u64 { u32::MAX } else { v as u32 }
}

fn mul_u32_to_u64(a: u32, b: u32) -> (p: u64)
    ensures
        p == (a as u64) * (b as u64),
{
    proof {
        assert((a as u64) * (b as u64) <= 0xffff_fffe_0000_0001u64) by (nonlinear_arith);
    }
    (a as u64) * (b as u64)
}

fn clamp_interval_u32(cur: (u32, u32), lo: u64, hi: u64) -> (res: Result<(u32, u32), i32>)
    requires
        cur.0 <= cur.1,
    ensures
        res.is_ok() ==> ({
            let (a, b) = res.unwrap();
            a <= b
                && a >= cur.0
                && b <= cur.1
                && (a as u64) >= (if lo > (u32::MAX as u64) { u32::MAX as u64 } else { lo })
                && (b as u64) <= (if hi > (u32::MAX as u64) { u32::MAX as u64 } else { hi })
        }),
{
    let l = clamp_u64_to_u32(lo);
    let h = clamp_u64_to_u32(hi);
    let nlo = if cur.0 > l { cur.0 } else { l };
    let nhi = if cur.1 < h { cur.1 } else { h };
    if nlo > nhi {
        Err(EINVAL)
    } else {
        Ok((nlo, nhi))
    }
}

fn read_interval(buf: &[u8], idx: usize, force_int: bool) -> (res: Result<(u32, u32), i32>)
    requires
        idx < 12usize,
        buf@.len() >= PCM_HW_PARAMS_SIZE,
    ensures
        res.is_ok() ==> ({
            let (a, b) = res.unwrap();
            a <= b
        }),
{
    let off = HW_INTERVALS_OFF + idx * 12;
    let mut min = snd_r32(buf, off);
    let mut max = snd_r32(buf, off + 4);
    let flags = snd_r32(buf, off + 8);
    if (flags & 8) != 0 {
        return Err(EINVAL);
    }
    if (flags & 1) != 0 && force_int {
        if min == u32::MAX {
            return Err(EINVAL);
        }
        min += 1;
    }
    if (flags & 2) != 0 && force_int {
        if max == 0 {
            return Err(EINVAL);
        }
        max -= 1;
    }
    if min > max || (min == max && (flags & 3) != 0) {
        return Err(EINVAL);
    }
    Ok((min, max))
}

fn write_interval(buf: &mut [u8], idx: usize, min: u32, max: u32)
    requires
        idx < 12usize,
        old(buf)@.len() >= PCM_HW_PARAMS_SIZE,
    ensures
        final(buf)@.len() == old(buf)@.len(),
{
    let off = HW_INTERVALS_OFF + idx * 12;
    snd_w32(buf, off, min);
    snd_w32(buf, off + 4, max);
    snd_w32(buf, off + 8, 4u32);
}

fn clear_mask_and_set_word0(buf: &mut [u8], mask_idx: usize, w0: u32)
    requires
        mask_idx < 3usize,
        old(buf)@.len() >= PCM_HW_PARAMS_SIZE,
    ensures
        final(buf)@.len() == old(buf)@.len(),
{
    let _len = buf.len();
    let base = HW_MASKS_OFF + mask_idx * 32;
    snd_w32(buf, base, w0);
    let mut k: usize = 1;
    while k < 8
        invariant
            1 <= k <= 8usize,
            base + 32usize <= buf@.len(),
            buf@.len() == old(buf)@.len(),
            buf@.len() <= usize::MAX,
        decreases 8usize - k,
    {
        snd_w32(buf, base + k * 4, 0u32);
        k += 1;
    }
}

fn format_mask_sample_bits_bounds(fmt_mask: u32, sb: (u32, u32)) -> (res: Option<(u32, u32, u32)>)
    ensures
        res.is_some() ==> ({
            let (m, lo, hi) = res.unwrap();
            m != 0u32 && lo <= hi && lo >= 8u32 && hi <= 32u32
        }),
{
    let fmts: [u32; 5] = [
        SNDRV_PCM_FORMAT_U8,
        SNDRV_PCM_FORMAT_S16_LE,
        SNDRV_PCM_FORMAT_S24_LE,
        SNDRV_PCM_FORMAT_S32_LE,
        SNDRV_PCM_FORMAT_FLOAT_LE,
    ];
    let bits: [u32; 5] = [8, 16, 32, 32, 32];
    let mut out_mask = 0u32;
    let mut min_b = 0u32;
    let mut max_b = 0u32;
    let mut i: usize = 0;
    while i < 5
        invariant
            0 <= i <= 5usize,
            out_mask == 0u32 ==> min_b == 0u32 && max_b == 0u32,
            out_mask != 0u32 ==> (min_b <= max_b && min_b >= 8u32 && max_b <= 32u32),
        decreases 5usize - i,
    {
        let f = fmts[i];
        let b = bits[i];
        if f < 32 && (b == 8 || b == 16 || b == 32) {
            if (fmt_mask & (1u32 << f)) != 0 && b >= sb.0 && b <= sb.1 {
                proof {
                    assert((out_mask | (1u32 << f)) != 0u32) by (bit_vector)
                        requires f < 32u32;
                }
                out_mask |= 1u32 << f;
                if min_b == 0 {
                    min_b = b;
                    max_b = b;
                } else {
                    if b < min_b {
                        min_b = b;
                    }
                    if b > max_b {
                        max_b = b;
                    }
                }
            }
        }
        i += 1;
    }
    if out_mask == 0 {
        None
    } else {
        Some((out_mask, min_b, max_b))
    }
}

fn pick_preferred_format(fmt_mask: u32) -> (res: Option<u32>)
    ensures
        res.is_some() ==> res.unwrap() < 32u32, {
    let pref: [u32; 5] = [
        SNDRV_PCM_FORMAT_S16_LE,
        SNDRV_PCM_FORMAT_S32_LE,
        SNDRV_PCM_FORMAT_FLOAT_LE,
        SNDRV_PCM_FORMAT_S24_LE,
        SNDRV_PCM_FORMAT_U8,
    ];
    let mut i: usize = 0;
    while i < 5
        invariant
            0 <= i <= 5usize,
        decreases 5usize - i,
    {
        let f = pref[i];
        if f < 32 && (fmt_mask & (1u32 << f)) != 0 {
            return Some(f);
        }
        i += 1;
    }
    None
}

fn pick_preferred_rate(rates_mask: u64, lo: u32, hi: u32) -> Option<(u32, u8)> {
    let prefs: [u32; 7] = [48000, 44100, 96000, 32000, 22050, 16000, 8000];
    let mut i: usize = 0;
    while i < 7
        invariant
            0 <= i <= 7usize,
        decreases 7usize - i,
    {
        let hz = prefs[i];
        if hz >= lo && hz <= hi {
            if let Some(vr) = hz_to_virtio_rate(hz) {
                if (vr as u64) < 64 && (rates_mask & (1u64 << (vr as u64))) != 0 {
                    return Some((hz, vr));
                }
            }
        }
        i += 1;
    }
    let mut bit: u32 = 0;
    while bit < 13
        invariant
            0 <= bit <= 13u32,
        decreases 13u32 - bit,
    {
        if (rates_mask & (1u64 << (bit as u64))) != 0 {
            let hz = virtio_rate_bit_to_hz(bit);
            if hz >= lo && hz <= hi {
                return Some((hz, bit as u8));
            }
        }
        bit += 1;
    }
    None
}

fn mul_u32_in_bounds(a: u32, b: u32, min_prod: u32, max_prod: u32) -> (ok: bool)
    requires
        min_prod <= max_prod,
    ensures
        ok <==> ((a as u64) * (b as u64) >= (min_prod as u64) && (a as u64) * (b as u64) <= (max_prod as u64)),
{
    let p = mul_u32_to_u64(a, b);
    p >= (min_prod as u64) && p <= (max_prod as u64)
}

fn pick_period_and_periods(
    ps: (u32, u32),
    pr: (u32, u32),
    bs: (u32, u32),
    target_ps: u32,
) -> (res: Result<(u32, u32), i32>)
    requires
        ps.0 <= ps.1 && ps.0 >= 1u32,
        pr.0 <= pr.1 && pr.0 >= 1u32 && pr.1 <= VIRTIO_SND_MAX_PERIODS,
        bs.0 <= bs.1 && bs.0 >= 1u32,
    ensures
        res.is_ok() ==> ({
            let (p_sz, p_cnt) = res.unwrap();
            p_sz >= ps.0 && p_sz <= ps.1
                && p_cnt >= pr.0 && p_cnt <= pr.1
                && (p_sz as u64) * (p_cnt as u64) >= (bs.0 as u64)
                && (p_sz as u64) * (p_cnt as u64) <= (bs.1 as u64)
        }),
{
    let try_ps = if target_ps < ps.0 {
        ps.0
    } else if target_ps > ps.1 {
        ps.1
    } else {
        target_ps
    };
    let min_pr_for_try = clamp_u64_to_u32(ceil_div_u64(bs.0 as u64, try_ps as u64));
    let max_pr_for_try = bs.1 / try_ps;
    let pr_lo = if pr.0 > min_pr_for_try { pr.0 } else { min_pr_for_try };
    let pr_hi = if pr.1 < max_pr_for_try { pr.1 } else { max_pr_for_try };
    if pr_lo <= pr_hi {
        let p_cnt = if 4u32 >= pr_lo && 4u32 <= pr_hi {
            4u32
        } else if 4u32 < pr_lo {
            pr_lo
        } else {
            pr_hi
        };
        if mul_u32_in_bounds(try_ps, p_cnt, bs.0, bs.1) {
            return Ok((try_ps, p_cnt));
        }
    }

    let mut cur_pr = pr.0;
    while cur_pr <= pr.1
        invariant
            pr.0 <= cur_pr <= pr.1 + 1,
            ps.0 <= ps.1 && ps.0 >= 1u32,
            pr.0 >= 1u32 && pr.1 <= VIRTIO_SND_MAX_PERIODS,
            bs.0 <= bs.1 && bs.0 >= 1u32,
        decreases (pr.1 as int) - (cur_pr as int) + 1,
    {
        let min_ps = clamp_u64_to_u32(ceil_div_u64(bs.0 as u64, cur_pr as u64));
        let max_ps = bs.1 / cur_pr;
        let lo = if ps.0 > min_ps { ps.0 } else { min_ps };
        let hi = if ps.1 < max_ps { ps.1 } else { max_ps };
        if lo <= hi {
            let p_sz = if try_ps >= lo && try_ps <= hi {
                try_ps
            } else if try_ps < lo {
                lo
            } else {
                hi
            };
            if mul_u32_in_bounds(p_sz, cur_pr, bs.0, bs.1) {
                return Ok((p_sz, cur_pr));
            }
        }
        cur_pr += 1;
    }
    Err(EINVAL)
}

/// Refine (or choose concrete parameters for) `struct snd_pcm_hw_params`.
pub fn refine_hw_params(
    buf: &mut [u8],
    caps: &VirtioPcmInfo,
    choose_single: bool,
) -> (res: Result<ChosenPcmParams, i32>)
    requires
        old(buf)@.len() >= PCM_HW_PARAMS_SIZE,
    ensures
        final(buf)@.len() == old(buf)@.len(),
        res.is_ok() && choose_single ==> ({
            let p = res.unwrap();
            p.frame_bytes >= 1u32
                && p.period_frames >= 1u32
                && p.periods >= VIRTIO_SND_MIN_PERIODS
                && p.periods <= VIRTIO_SND_MAX_PERIODS
                && p.buffer_frames == p.period_frames * p.periods
                && p.period_bytes == p.period_frames * p.frame_bytes
                && p.buffer_bytes == p.buffer_frames * p.frame_bytes
                && p.buffer_bytes <= VIRTIO_SND_MAX_BUFFER_BYTES
        }),
{
    let allowed_access = (1u32 << SNDRV_PCM_ACCESS_MMAP_INTERLEAVED)
        | (1u32 << SNDRV_PCM_ACCESS_RW_INTERLEAVED);
    let access_mask = snd_r32(buf, HW_MASKS_OFF + HW_PARAM_ACCESS * 32) & allowed_access;
    if access_mask == 0 {
        return Err(EINVAL);
    }
    let hw_fmt_mask = virtio_formats_to_alsa_mask(caps.formats);
    let raw_fmt_mask = snd_r32(buf, HW_MASKS_OFF + HW_PARAM_FORMAT * 32) & hw_fmt_mask;
    if raw_fmt_mask == 0 {
        return Err(EINVAL);
    }
    let subfmt_mask = snd_r32(buf, HW_MASKS_OFF + HW_PARAM_SUBFORMAT * 32)
        & (1u32 << SNDRV_PCM_SUBFORMAT_STD);
    if subfmt_mask == 0 {
        return Err(EINVAL);
    }

    let cmin = if caps.channels_min == 0 { 1u32 } else { caps.channels_min as u32 };
    let cmax = if caps.channels_max < caps.channels_min { cmin } else { caps.channels_max as u32 };

    let mut sb = read_interval(buf, HW_INTERVAL_SAMPLE_BITS, true)?;
    let mut fb = clamp_interval_u32(read_interval(buf, HW_INTERVAL_FRAME_BITS, true)?, 8, 8160)?;
    let mut ch = clamp_interval_u32(
        read_interval(buf, HW_INTERVAL_CHANNELS, true)?,
        cmin as u64,
        cmax as u64,
    )?;
    let raw_rate = read_interval(buf, HW_INTERVAL_RATE, true)?;
    let Some(r_bounds) = rate_bounds_in_mask(caps.rates, raw_rate.0, raw_rate.1) else {
        return Err(EINVAL);
    };
    let rate = r_bounds;
    let mut pt = read_interval(buf, HW_INTERVAL_PERIOD_TIME, false)?;
    let mut ps = clamp_interval_u32(read_interval(buf, HW_INTERVAL_PERIOD_SIZE, true)?, 1, u32::MAX as u64)?;
    let mut pb = clamp_interval_u32(
        read_interval(buf, HW_INTERVAL_PERIOD_BYTES, true)?,
        VIRTIO_SND_MIN_PERIOD_BYTES as u64,
        VIRTIO_SND_MAX_PERIOD_BYTES as u64,
    )?;
    let mut pr = clamp_interval_u32(
        read_interval(buf, HW_INTERVAL_PERIODS, true)?,
        VIRTIO_SND_MIN_PERIODS as u64,
        VIRTIO_SND_MAX_PERIODS as u64,
    )?;
    let mut bt = read_interval(buf, HW_INTERVAL_BUFFER_TIME, false)?;
    let mut bs = clamp_interval_u32(read_interval(buf, HW_INTERVAL_BUFFER_SIZE, true)?, 2, u32::MAX as u64)?;
    let mut bb = clamp_interval_u32(
        read_interval(buf, HW_INTERVAL_BUFFER_BYTES, true)?,
        (VIRTIO_SND_MIN_PERIOD_BYTES * VIRTIO_SND_MIN_PERIODS) as u64,
        VIRTIO_SND_MAX_BUFFER_BYTES as u64,
    )?;

    let mut fmt_mask = raw_fmt_mask;
    let mut pass: u32 = 0;
    while pass < 3
        invariant
            0 <= pass <= 3u32,
            sb.0 <= sb.1,
            fb.0 <= fb.1 && fb.1 <= 8160u32,
            ch.0 <= ch.1 && ch.0 >= 1u32 && ch.1 <= 255u32,
            rate.0 <= rate.1 && rate.0 >= 5512u32 && rate.1 <= 192_000u32,
            pt.0 <= pt.1,
            ps.0 <= ps.1 && ps.0 >= 1u32,
            pb.0 <= pb.1 && pb.0 >= 1u32,
            pr.0 <= pr.1 && pr.0 >= VIRTIO_SND_MIN_PERIODS && pr.1 <= VIRTIO_SND_MAX_PERIODS,
            bt.0 <= bt.1,
            bs.0 <= bs.1 && bs.0 >= 1u32,
            bb.0 <= bb.1 && bb.0 >= 1u32 && bb.1 <= VIRTIO_SND_MAX_BUFFER_BYTES,
        decreases 3u32 - pass,
    {
        let Some((nf, sb_lo, sb_hi)) = format_mask_sample_bits_bounds(fmt_mask, sb) else {
            return Err(EINVAL);
        };
        fmt_mask = nf;
        sb = (sb_lo, sb_hi);

        fb = clamp_interval_u32(fb, mul_u32_to_u64(sb.0, ch.0), mul_u32_to_u64(sb.1, ch.1))?;
        sb = clamp_interval_u32(
            sb,
            ceil_div_u64(fb.0 as u64, ch.1 as u64),
            (fb.1 as u64) / (ch.0 as u64),
        )?;
        ch = clamp_interval_u32(
            ch,
            ceil_div_u64(fb.0 as u64, sb.1 as u64),
            (fb.1 as u64) / (sb.0 as u64),
        )?;

        let lo_fbytes = fb.0 / 8;
        let hi_fbytes = clamp_u64_to_u32(ceil_div_u64(fb.1 as u64, 8));
        if lo_fbytes == 0 || hi_fbytes == 0 {
            return Err(EINVAL);
        }

        pb = clamp_interval_u32(pb, mul_u32_to_u64(ps.0, lo_fbytes), mul_u32_to_u64(ps.1, hi_fbytes))?;
        ps = clamp_interval_u32(ps, ceil_div_u64(pb.0 as u64, hi_fbytes as u64), (pb.1 as u64) / (lo_fbytes as u64))?;

        pt = clamp_interval_u32(
            pt,
            mul_u32_to_u64(ps.0, 1_000_000u32) / (rate.1 as u64),
            ceil_div_u64(mul_u32_to_u64(ps.1, 1_000_000u32), rate.0 as u64),
        )?;
        ps = clamp_interval_u32(
            ps,
            mul_u32_to_u64(pt.0, rate.0) / 1_000_000u64,
            ceil_div_u64(mul_u32_to_u64(pt.1, rate.1), 1_000_000u64),
        )?;
        if ps.0 == 0 {
            return Err(EINVAL);
        }

        bs = clamp_interval_u32(
            bs,
            mul_u32_to_u64(ps.0, pr.0),
            mul_u32_to_u64(ps.1, pr.1),
        )?;
        bb = clamp_interval_u32(bb, mul_u32_to_u64(bs.0, lo_fbytes), mul_u32_to_u64(bs.1, hi_fbytes))?;
        bs = clamp_interval_u32(bs, ceil_div_u64(bb.0 as u64, hi_fbytes as u64), (bb.1 as u64) / (lo_fbytes as u64))?;
        if bs.0 == 0 {
            return Err(EINVAL);
        }

        pr = clamp_interval_u32(
            pr,
            ceil_div_u64(bs.0 as u64, ps.1 as u64),
            (bs.1 as u64) / (ps.0 as u64),
        )?;
        ps = clamp_interval_u32(
            ps,
            ceil_div_u64(bs.0 as u64, pr.1 as u64),
            (bs.1 as u64) / (pr.0 as u64),
        )?;
        if ps.0 == 0 {
            return Err(EINVAL);
        }

        bt = clamp_interval_u32(
            bt,
            mul_u32_to_u64(bs.0, 1_000_000u32) / (rate.1 as u64),
            ceil_div_u64(mul_u32_to_u64(bs.1, 1_000_000u32), rate.0 as u64),
        )?;
        bs = clamp_interval_u32(
            bs,
            mul_u32_to_u64(bt.0, rate.0) / 1_000_000u64,
            ceil_div_u64(mul_u32_to_u64(bt.1, rate.1), 1_000_000u64),
        )?;
        if bs.0 == 0 {
            return Err(EINVAL);
        }
        pass += 1;
    }

    if !choose_single {
        clear_mask_and_set_word0(buf, HW_PARAM_ACCESS, access_mask);
        clear_mask_and_set_word0(buf, HW_PARAM_FORMAT, fmt_mask);
        clear_mask_and_set_word0(buf, HW_PARAM_SUBFORMAT, subfmt_mask);
        write_interval(buf, HW_INTERVAL_SAMPLE_BITS, sb.0, sb.1);
        write_interval(buf, HW_INTERVAL_FRAME_BITS, fb.0, fb.1);
        write_interval(buf, HW_INTERVAL_CHANNELS, ch.0, ch.1);
        write_interval(buf, HW_INTERVAL_RATE, rate.0, rate.1);
        write_interval(buf, HW_INTERVAL_PERIOD_TIME, pt.0, pt.1);
        write_interval(buf, HW_INTERVAL_PERIOD_SIZE, ps.0, ps.1);
        write_interval(buf, HW_INTERVAL_PERIOD_BYTES, pb.0, pb.1);
        write_interval(buf, HW_INTERVAL_PERIODS, pr.0, pr.1);
        write_interval(buf, HW_INTERVAL_BUFFER_TIME, bt.0, bt.1);
        write_interval(buf, HW_INTERVAL_BUFFER_SIZE, bs.0, bs.1);
        write_interval(buf, HW_INTERVAL_BUFFER_BYTES, bb.0, bb.1);
        write_interval(buf, HW_INTERVAL_TICK_TIME, 1000, 1000);
        snd_w32(buf, HW_RMASK_OFF, 0);
        snd_w32(buf, HW_CMASK_OFF, 0xffff_ffff);
        snd_w32(buf, HW_INFO_OFF, SNDRV_PCM_INFO_FLAGS);
        let msb = if sb.0 == sb.1 { sb.0 } else { 0 };
        snd_w32(buf, HW_MSBITS_OFF, msb);
        snd_w32(buf, HW_RATE_NUM_OFF, if rate.0 == rate.1 { rate.0 } else { 0 });
        snd_w32(buf, HW_RATE_DEN_OFF, 1);
        snd_w64(buf, HW_FIFO_SIZE_OFF, 0);
        return Ok(ChosenPcmParams::default_pcm());
    }

    let access = if (access_mask & (1u32 << SNDRV_PCM_ACCESS_RW_INTERLEAVED)) != 0 {
        SNDRV_PCM_ACCESS_RW_INTERLEAVED
    } else {
        SNDRV_PCM_ACCESS_MMAP_INTERLEAVED
    };
    let Some(alsa_format) = pick_preferred_format(fmt_mask) else {
        return Err(EINVAL);
    };
    let Some(virtio_format) = alsa_fmt_to_virtio(alsa_format) else {
        return Err(EINVAL);
    };
    let sbytes = alsa_fmt_bytes(alsa_format);
    let sample_bits = sbytes * 8;
    let msbits = alsa_fmt_msbits(alsa_format);
    if sample_bits < sb.0 || sample_bits > sb.1 {
        return Err(EINVAL);
    }

    let channels = if 2u32 >= ch.0 && 2u32 <= ch.1 {
        2u32
    } else if 2u32 < ch.0 {
        ch.0
    } else {
        ch.1
    };
    proof {
        assert(channels <= 255u32);
        assert(sbytes <= 4u32 && sample_bits <= 32u32);
        assert(sbytes * channels <= 1020u32) by (nonlinear_arith)
            requires sbytes <= 4u32, channels <= 255u32;
        assert(sample_bits * channels <= 8160u32) by (nonlinear_arith)
            requires sample_bits <= 32u32, channels <= 255u32;
    }
    let frame_bytes = sbytes * channels;
    let frame_bits = sample_bits * channels;
    if frame_bits < fb.0 || frame_bits > fb.1 {
        return Err(EINVAL);
    }

    let Some((chosen_rate, virtio_rate)) = pick_preferred_rate(caps.rates, rate.0, rate.1) else {
        return Err(EINVAL);
    };

    let ps_f = clamp_interval_u32(
        ps,
        ceil_div_u64(pb.0 as u64, frame_bytes as u64),
        (pb.1 as u64) / (frame_bytes as u64),
    )?;
    let ps_t = clamp_interval_u32(
        ps_f,
        mul_u32_to_u64(pt.0, chosen_rate) / 1_000_000u64,
        ceil_div_u64(mul_u32_to_u64(pt.1, chosen_rate), 1_000_000u64),
    )?;
    if ps_t.0 == 0 {
        return Err(EINVAL);
    }
    let bs_b = clamp_interval_u32(
        bs,
        ceil_div_u64(bb.0 as u64, frame_bytes as u64),
        (bb.1 as u64) / (frame_bytes as u64),
    )?;
    let bs_t = clamp_interval_u32(
        bs_b,
        mul_u32_to_u64(bt.0, chosen_rate) / 1_000_000u64,
        ceil_div_u64(mul_u32_to_u64(bt.1, chosen_rate), 1_000_000u64),
    )?;
    let bs_max_hw = VIRTIO_SND_MAX_BUFFER_BYTES / frame_bytes;
    let bs_fin = clamp_interval_u32(bs_t, 2, bs_max_hw as u64)?;
    let target_ps = if chosen_rate >= 44100 { 1024u32 } else { 512u32 };
    let (period_frames, periods) = pick_period_and_periods(ps_t, pr, bs_fin, target_ps)?;

    let bf_u64 = mul_u32_to_u64(period_frames, periods);
    proof {
        assert(bf_u64 <= (bs_fin.1 as u64));
        assert((bs_fin.1 as u64) * (frame_bytes as u64) <= (VIRTIO_SND_MAX_BUFFER_BYTES as u64)) by (nonlinear_arith)
            requires frame_bytes >= 1u32, bs_fin.1 <= VIRTIO_SND_MAX_BUFFER_BYTES / frame_bytes;
        assert(bf_u64 * (frame_bytes as u64) <= (VIRTIO_SND_MAX_BUFFER_BYTES as u64)) by (nonlinear_arith)
            requires bf_u64 <= (bs_fin.1 as u64), (bs_fin.1 as u64) * (frame_bytes as u64) <= (VIRTIO_SND_MAX_BUFFER_BYTES as u64);
        assert((period_frames as u64) * (frame_bytes as u64) <= bf_u64 * (frame_bytes as u64)) by (nonlinear_arith)
            requires periods >= 2u32, frame_bytes >= 1u32, bf_u64 == (period_frames as u64) * (periods as u64);
    }
    let period_bytes = period_frames * frame_bytes;
    let buffer_frames = bf_u64 as u32;
    let buffer_bytes = buffer_frames * frame_bytes;
    let period_time = clamp_u64_to_u32(mul_u32_to_u64(period_frames, 1_000_000u32) / (chosen_rate as u64));
    let buffer_time = clamp_u64_to_u32((bf_u64 * 1_000_000u64) / (chosen_rate as u64));

    clear_mask_and_set_word0(buf, HW_PARAM_ACCESS, 1u32 << access);
    clear_mask_and_set_word0(buf, HW_PARAM_FORMAT, 1u32 << alsa_format);
    clear_mask_and_set_word0(buf, HW_PARAM_SUBFORMAT, 1u32 << SNDRV_PCM_SUBFORMAT_STD);
    write_interval(buf, HW_INTERVAL_SAMPLE_BITS, sample_bits, sample_bits);
    write_interval(buf, HW_INTERVAL_FRAME_BITS, frame_bits, frame_bits);
    write_interval(buf, HW_INTERVAL_CHANNELS, channels, channels);
    write_interval(buf, HW_INTERVAL_RATE, chosen_rate, chosen_rate);
    write_interval(buf, HW_INTERVAL_PERIOD_TIME, period_time, period_time);
    write_interval(buf, HW_INTERVAL_PERIOD_SIZE, period_frames, period_frames);
    write_interval(buf, HW_INTERVAL_PERIOD_BYTES, period_bytes, period_bytes);
    write_interval(buf, HW_INTERVAL_PERIODS, periods, periods);
    write_interval(buf, HW_INTERVAL_BUFFER_TIME, buffer_time, buffer_time);
    write_interval(buf, HW_INTERVAL_BUFFER_SIZE, buffer_frames, buffer_frames);
    write_interval(buf, HW_INTERVAL_BUFFER_BYTES, buffer_bytes, buffer_bytes);
    write_interval(buf, HW_INTERVAL_TICK_TIME, 1000, 1000);
    snd_w32(buf, HW_RMASK_OFF, 0);
    snd_w32(buf, HW_CMASK_OFF, 0xffff_ffff);
    snd_w32(buf, HW_INFO_OFF, SNDRV_PCM_INFO_FLAGS);
    snd_w32(buf, HW_MSBITS_OFF, msbits);
    snd_w32(buf, HW_RATE_NUM_OFF, chosen_rate);
    snd_w32(buf, HW_RATE_DEN_OFF, 1);
    snd_w64(buf, HW_FIFO_SIZE_OFF, 0);

    Ok(ChosenPcmParams {
        access,
        alsa_format,
        virtio_format,
        sample_bits,
        msbits,
        frame_bits,
        frame_bytes,
        channels,
        rate: chosen_rate,
        virtio_rate,
        period_frames,
        period_bytes,
        periods,
        buffer_frames,
        buffer_bytes,
    })
}

/// Compute an ALSA boundary >= `buffer_frames` fitting below `i64::MAX`.
pub fn compute_pcm_boundary(buffer_frames: u64) -> (b: u64)
    requires
        buffer_frames >= 1u64 && buffer_frames <= (i64::MAX as u64) / 2u64,
    ensures
        b >= buffer_frames,
        b <= (i64::MAX as u64),
{
    let limit = (i64::MAX as u64) / 2;
    let mut b = buffer_frames;
    while b <= limit
        invariant
            b >= 1u64,
            buffer_frames <= b,
            b <= (i64::MAX as u64),
        decreases (i64::MAX as u64) - b,
    {
        if b > (i64::MAX as u64) - b {
            break;
        }
        b *= 2;
    }
    b
}

/// Reconcile a wrapped userspace `appl_ptr` (mod `boundary`) against monotonic `cur_appl`.
pub fn sync_user_appl_ptr(cur_appl: u64, user_appl: u64, boundary: u64) -> u64
    requires
        boundary >= 1u64,
{
    let ua = user_appl % boundary;
    let cur_mod = cur_appl % boundary;
    let fwd = if ua >= cur_mod {
        ua - cur_mod
    } else {
        (boundary - cur_mod) + ua
    };
    let half = boundary / 2;
    if fwd <= half {
        cur_appl.saturating_add(fwd)
    } else {
        let rev = boundary - fwd;
        cur_appl.saturating_sub(rev)
    }
}

/// Pure verified model of PCM stream pointers & state transitions.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PcmRingState {
    pub state: u32,
    pub period_frames: u64,
    pub periods: u64,
    pub buffer_frames: u64,
    pub frame_bytes: u32,
    pub hw_ptr: u64,
    pub submitted_ptr: u64,
    pub appl_ptr: u64,
    pub avail_min: u64,
    pub start_threshold: u64,
    pub stop_threshold: u64,
    pub boundary: u64,
}

impl PcmRingState {
    pub open spec fn spec_wf(&self) -> bool {
        self.frame_bytes > 0u32
            && self.period_frames > 0u64
            && self.periods >= (VIRTIO_SND_MIN_PERIODS as u64)
            && self.periods <= (VIRTIO_SND_MAX_PERIODS as u64)
            && self.buffer_frames > 0u64
            && self.buffer_frames == self.period_frames * self.periods
            && self.buffer_frames * (self.frame_bytes as u64) <= (VIRTIO_SND_MAX_BUFFER_BYTES as u64)
            && self.boundary >= self.buffer_frames
            && self.hw_ptr <= self.submitted_ptr
    }

    pub fn new(chosen: &ChosenPcmParams) -> (res: Option<Self>)
        ensures
            res.is_some() ==> res.unwrap().spec_wf(),
    {
        if chosen.frame_bytes == 0
            || chosen.period_frames == 0
            || chosen.periods < VIRTIO_SND_MIN_PERIODS
            || chosen.periods > VIRTIO_SND_MAX_PERIODS
        {
            return None;
        }
        let pf = chosen.period_frames as u64;
        let prs = chosen.periods as u64;
        let bf = pf.checked_mul(prs)?;
        let bb = bf.checked_mul(chosen.frame_bytes as u64)?;
        if bf == 0 || bb > VIRTIO_SND_MAX_BUFFER_BYTES as u64 || bf > (i64::MAX as u64) / 2 {
            return None;
        }
        let boundary = compute_pcm_boundary(bf);
        Some(PcmRingState {
            state: SNDRV_PCM_STATE_SETUP,
            period_frames: pf,
            periods: prs,
            buffer_frames: bf,
            frame_bytes: chosen.frame_bytes,
            hw_ptr: 0,
            submitted_ptr: 0,
            appl_ptr: 0,
            avail_min: pf,
            start_threshold: pf,
            stop_threshold: bf,
            boundary,
        })
    }

    pub fn reset_ptrs(&mut self, new_state: u32)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).state == new_state,
            final(self).hw_ptr == 0u64,
            final(self).submitted_ptr == 0u64,
            final(self).appl_ptr == 0u64,
    {
        self.state = new_state;
        self.hw_ptr = 0;
        self.submitted_ptr = 0;
        self.appl_ptr = 0;
    }

    /// Free frames writable in playback ring buffer (`0..=buffer_frames`).
    pub fn playback_avail(&self) -> (avail: u64)
        requires
            self.spec_wf(),
        ensures
            avail <= self.buffer_frames,
    {
        let used = self.appl_ptr.saturating_sub(self.hw_ptr);
        if used >= self.buffer_frames {
            0
        } else {
            self.buffer_frames - used
        }
    }

    /// Readable frames in capture ring buffer (`0..=buffer_frames`).
    pub fn capture_avail(&self) -> (avail: u64)
        requires
            self.spec_wf(),
    {
        self.hw_ptr.saturating_sub(self.appl_ptr)
    }

    pub fn in_flight_periods(&self) -> u64
        requires
            self.spec_wf(),
    {
        (self.submitted_ptr - self.hw_ptr) / self.period_frames
    }

    pub fn can_submit_period(&self) -> bool
        requires
            self.spec_wf(),
    {
        let next_sub = match self.submitted_ptr.checked_add(self.period_frames) {
            Some(v) => v,
            None => return false,
        };
        next_sub <= self.appl_ptr && (self.submitted_ptr - self.hw_ptr) < self.buffer_frames
    }

    pub fn on_period_submitted(&mut self, frames: u64)
        requires
            old(self).spec_wf(),
            frames == old(self).period_frames,
            (old(self).submitted_ptr as int) + (frames as int) <= (u64::MAX as int),
        ensures
            final(self).spec_wf(),
            final(self).submitted_ptr == old(self).submitted_ptr + frames,
            final(self).period_frames == old(self).period_frames,
            final(self).periods == old(self).periods,
            final(self).buffer_frames == old(self).buffer_frames,
            final(self).frame_bytes == old(self).frame_bytes,
            final(self).boundary == old(self).boundary,
    {
        self.submitted_ptr += frames;
    }

    pub proof fn lemma_ring_bounds(&self)
        requires
            self.spec_wf(),
        ensures
            (self.buffer_frames as int) <= (VIRTIO_SND_MAX_BUFFER_BYTES as int),
            (self.period_frames as int) <= (VIRTIO_SND_MAX_BUFFER_BYTES as int),
            (self.frame_bytes as int) <= (VIRTIO_SND_MAX_BUFFER_BYTES as int),
            (self.buffer_frames as int) * (self.frame_bytes as int) <= (VIRTIO_SND_MAX_BUFFER_BYTES as int),
            (self.period_frames as int) * (self.frame_bytes as int) <= (VIRTIO_SND_MAX_BUFFER_BYTES as int),
    {
        assert((self.buffer_frames as int) * (self.frame_bytes as int) <= (VIRTIO_SND_MAX_BUFFER_BYTES as int));
        assert((self.buffer_frames as int) <= (VIRTIO_SND_MAX_BUFFER_BYTES as int)) by (nonlinear_arith)
            requires
                self.frame_bytes >= 1u32,
                (self.buffer_frames as int) * (self.frame_bytes as int) <= (VIRTIO_SND_MAX_BUFFER_BYTES as int);
        assert((self.period_frames as int) * (self.frame_bytes as int) <= (self.buffer_frames as int) * (self.frame_bytes as int)) by (nonlinear_arith)
            requires
                self.periods >= 1u64,
                self.buffer_frames == self.period_frames * self.periods,
                self.frame_bytes >= 1u32;
        assert((self.period_frames as int) <= (VIRTIO_SND_MAX_BUFFER_BYTES as int)) by (nonlinear_arith)
            requires
                self.frame_bytes >= 1u32,
                (self.period_frames as int) * (self.frame_bytes as int) <= (VIRTIO_SND_MAX_BUFFER_BYTES as int);
        assert((self.frame_bytes as int) <= (VIRTIO_SND_MAX_BUFFER_BYTES as int)) by (nonlinear_arith)
            requires
                self.buffer_frames >= 1u64,
                (self.buffer_frames as int) * (self.frame_bytes as int) <= (VIRTIO_SND_MAX_BUFFER_BYTES as int);
    }

    pub fn on_period_completed(&mut self, frames: u64)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
    {
        let next = self.hw_ptr.saturating_add(frames);
        self.hw_ptr = if next > self.submitted_ptr { self.submitted_ptr } else { next };
    }

    pub fn ring_byte_offset(&self, frame_idx: u64) -> (off: usize)
        requires
            self.spec_wf(),
        ensures
            off < (VIRTIO_SND_MAX_BUFFER_BYTES as usize),
    {
        let f_mod = frame_idx % self.buffer_frames;
        proof {
            assert(f_mod < self.buffer_frames);
            assert(self.buffer_frames <= (VIRTIO_SND_MAX_BUFFER_BYTES as u64)) by (nonlinear_arith)
                requires self.frame_bytes > 0u32, self.buffer_frames * (self.frame_bytes as u64) <= (VIRTIO_SND_MAX_BUFFER_BYTES as u64);
            assert(f_mod * (self.frame_bytes as u64) < self.buffer_frames * (self.frame_bytes as u64)) by (nonlinear_arith)
                requires f_mod < self.buffer_frames && self.frame_bytes > 0u32;
        }
        let bytes = f_mod * (self.frame_bytes as u64);
        bytes as usize
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PcmMmapKind {
    Data(usize),
    Status,
    Control,
}

/// Validate `mmap()` on `/dev/snd/pcmC*D*`: support DATA (`off == 0`), STATUS
/// (`off == 0x8000_0000`, 4 KiB), and CONTROL (`off == 0x8100_0000`, 4 KiB)
/// pages for low-latency AAudio/PipeWire MMAP streaming.
pub fn validate_pcm_mmap(off: u64, len: u64, n_pages: usize) -> (res: Result<PcmMmapKind, i32>)
    ensures
        off == SNDRV_PCM_MMAP_OFFSET_STATUS && len == 4096u64
            ==> res == Ok::<PcmMmapKind, i32>(PcmMmapKind::Status),
        off == SNDRV_PCM_MMAP_OFFSET_CONTROL && len == 4096u64
            ==> res == Ok::<PcmMmapKind, i32>(PcmMmapKind::Control),
        match res {
            Ok(PcmMmapKind::Data(p)) => p < n_pages,
            _ => true,
        },
{
    if off == SNDRV_PCM_MMAP_OFFSET_STATUS {
        if len != 4096u64 {
            return Err(EINVAL);
        }
        return Ok(PcmMmapKind::Status);
    }
    if off == SNDRV_PCM_MMAP_OFFSET_CONTROL {
        if len != 4096u64 {
            return Err(EINVAL);
        }
        return Ok(PcmMmapKind::Control);
    }
    if off >= SNDRV_PCM_MMAP_OFFSET_STATUS_THRESHOLD {
        return Err(ENXIO);
    }
    if (off & 4095u64) != 0 || len == 0 || (len & 4095u64) != 0 {
        return Err(EINVAL);
    }
    let total_bytes = (n_pages as u64).saturating_mul(4096u64);
    let end = match off.checked_add(len) {
        Some(e) => e,
        None => return Err(EINVAL),
    };
    if end > total_bytes {
        return Err(EINVAL);
    }
    let start_page = (off / 4096u64) as usize;
    if start_page >= n_pages {
        return Err(EINVAL);
    }
    Ok(PcmMmapKind::Data(start_page))
}

} // verus!
