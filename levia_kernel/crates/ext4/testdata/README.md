# small.ext4

A 4 MiB ext4 image with the features `avos/vm/disk.ext4` has -- 1 KiB blocks,
`64bit`, `flex_bg`, `extent`, `dir_index`, `metadata_csum`,
`metadata_csum_seed`, `orphan_file`, a journal -- and, unlike that disk, a
hash-indexed directory, a multi-block extent-mapped file and both kinds of
symlink, so the host tests exercise every read path. Made with e2fsprogs
1.47 (Homebrew):

    mke2fs -q -t ext4 -b 1024 -O metadata_csum_seed,orphan_file \
        -E root_owner=0:0 -U 5ca1ab1e-0000-4000-8000-00000000a705 \
        -L avos-m5 small.ext4 4M
    debugfs -w -f cmds small.ext4    # HELLO; dir/f1..f200; dir/sub/big
                                     # (300,000 bytes, byte i = (7i+3) % 251);
                                     # symlink link -> dir/sub/big;
                                     # symlink longlink -> /xxx.../target (88 bytes)
    e2fsck -fyD small.ext4           # rebuild dir/ as an htree

`e2fsck -fn small.ext4` is clean. The tests copy it before writing.

# journal.ext4

`small.ext4` with three committed transactions left in its journal
(`needs_recovery`), for the jbd2 replay test. debugfs 1.47:

    printf 'jo -c\njw -b 3000,3001 A\njw -b 3002 B\njw -r 3001\njc\n' > cmds
    debugfs -w -f cmds journal.ext4

where A is 2048 bytes, byte i = (13i+5) % 256, and B 1024 bytes, byte i =
(7i+1) % 256. The third transaction revokes 3001, so a correct replay
writes 3000 and 3002 only -- as `e2fsck -fy` on a copy confirms.
