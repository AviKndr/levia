// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Single-source Verus eraser macro (`verus_erase::verus!`).
//!
//! When Verus checks a crate (`verus_keep_ghost` set), `vstd::prelude::verus!`
//! typechecks specifications and discharges proofs via Z3. When Bazel builds the
//! kernel or host unit tests (`verus_keep_ghost` unset), this macro erases all
//! Verus-only items (`spec fn`, `proof fn`, `axiom fn`, `broadcast use/fn/group`,
//! `global size_of/layout`, `#[verifier::...]`), ghost `proof { ... }` blocks,
//! specification clauses (`requires`/`ensures`/`decreases`/`recommends`/
//! `invariant`), named return syntax `-> (r: T)` -> `-> T`, `exec` qualifiers,
//! and bare proof statements (`assert(...)`, `assume(...)`, `reveal(...)`),
//! emitting exact executable Rust tokens with zero dependencies and zero `unsafe`.

extern crate proc_macro;

use proc_macro::{Delimiter, Group, Ident, Punct, Spacing, Span, TokenStream, TokenTree};

#[proc_macro]
pub fn verus(input: TokenStream) -> TokenStream {
    let tokens: Vec<TokenTree> = input.into_iter().collect();
    let out = transform_items(&tokens);
    out.into_iter().collect()
}

/// Erase Verus `tokenized_state_machine!` declarations to empty zero-sized
/// placeholder types (`Instance` + one ZST struct per declared field) so code
/// referencing `proto::Instance` and `proto::<field>` in `Tracked<...>` or
/// `Atomic*<_, proto::<field>, _>` compiles cleanly in non-Verus builds.
#[proc_macro]
pub fn tokenized_state_machine(input: TokenStream) -> TokenStream {
    let tokens: Vec<TokenTree> = input.into_iter().collect();
    let Some((mod_name, type_params, fields)) = parse_state_machine(&tokens) else {
        return TokenStream::new();
    };
    let span = mod_name.span();
    let mut body = Vec::new();
    push_struct_unit(&mut body, Ident::new("Instance", span), &type_params);
    for field in fields {
        push_struct_unit(&mut body, field, &type_params);
    }

    let mut out = Vec::new();
    // #[allow(non_snake_case, non_camel_case_types, dead_code)]
    out.push(TokenTree::Punct(Punct::new('#', Spacing::Alone)));
    let allow_args = vec![
        TokenTree::Ident(Ident::new("non_snake_case", span)),
        TokenTree::Punct(Punct::new(',', Spacing::Alone)),
        TokenTree::Ident(Ident::new("non_camel_case_types", span)),
        TokenTree::Punct(Punct::new(',', Spacing::Alone)),
        TokenTree::Ident(Ident::new("dead_code", span)),
    ];
    let allow_inner = vec![
        TokenTree::Ident(Ident::new("allow", span)),
        TokenTree::Group(Group::new(Delimiter::Parenthesis, allow_args.into_iter().collect())),
    ];
    out.push(TokenTree::Group(Group::new(
        Delimiter::Bracket,
        allow_inner.into_iter().collect(),
    )));
    out.push(TokenTree::Ident(Ident::new("pub", span)));
    out.push(TokenTree::Ident(Ident::new("mod", span)));
    out.push(TokenTree::Ident(mod_name));
    out.push(TokenTree::Group(Group::new(
        Delimiter::Brace,
        body.into_iter().collect(),
    )));
    out.into_iter().collect()
}

fn push_struct_unit(out: &mut Vec<TokenTree>, name: Ident, type_params: &[Ident]) {
    let span = name.span();
    out.push(TokenTree::Ident(Ident::new("pub", span)));
    out.push(TokenTree::Ident(Ident::new("struct", span)));
    out.push(TokenTree::Ident(name));
    if type_params.is_empty() {
        out.push(TokenTree::Punct(Punct::new(';', Spacing::Alone)));
        return;
    }
    out.push(TokenTree::Punct(Punct::new('<', Spacing::Alone)));
    for (idx, param) in type_params.iter().enumerate() {
        if idx > 0 {
            out.push(TokenTree::Punct(Punct::new(',', Spacing::Alone)));
        }
        out.push(TokenTree::Ident(param.clone()));
        out.push(TokenTree::Punct(Punct::new(':', Spacing::Alone)));
        out.push(TokenTree::Punct(Punct::new('?', Spacing::Alone)));
        out.push(TokenTree::Ident(Ident::new("Sized", param.span())));
        out.push(TokenTree::Punct(Punct::new('=', Spacing::Alone)));
        out.push(TokenTree::Group(Group::new(Delimiter::Parenthesis, TokenStream::new())));
    }
    out.push(TokenTree::Punct(Punct::new('>', Spacing::Alone)));
    let mut ptr_tuple = Vec::new();
    for (idx, param) in type_params.iter().enumerate() {
        if idx > 0 {
            ptr_tuple.push(TokenTree::Punct(Punct::new(',', Spacing::Alone)));
        }
        ptr_tuple.push(TokenTree::Punct(Punct::new('*', Spacing::Alone)));
        ptr_tuple.push(TokenTree::Ident(Ident::new("const", param.span())));
        ptr_tuple.push(TokenTree::Ident(param.clone()));
    }
    if type_params.len() > 1 {
        let tup = Group::new(Delimiter::Parenthesis, ptr_tuple.into_iter().collect());
        ptr_tuple = vec![TokenTree::Group(tup)];
    }
    let mut pd_inner = vec![
        TokenTree::Ident(Ident::new("fn", span)),
        TokenTree::Group(Group::new(Delimiter::Parenthesis, TokenStream::new())),
        TokenTree::Punct(Punct::new('-', Spacing::Joint)),
        TokenTree::Punct(Punct::new('>', Spacing::Alone)),
    ];
    pd_inner.extend(ptr_tuple);
    let mut pd = vec![
        TokenTree::Ident(Ident::new("core", span)),
        TokenTree::Punct(Punct::new(':', Spacing::Joint)),
        TokenTree::Punct(Punct::new(':', Spacing::Alone)),
        TokenTree::Ident(Ident::new("marker", span)),
        TokenTree::Punct(Punct::new(':', Spacing::Joint)),
        TokenTree::Punct(Punct::new(':', Spacing::Alone)),
        TokenTree::Ident(Ident::new("PhantomData", span)),
        TokenTree::Punct(Punct::new('<', Spacing::Alone)),
    ];
    pd.extend(pd_inner);
    pd.push(TokenTree::Punct(Punct::new('>', Spacing::Alone)));
    out.push(TokenTree::Group(Group::new(
        Delimiter::Parenthesis,
        pd.into_iter().collect(),
    )));
    out.push(TokenTree::Punct(Punct::new(';', Spacing::Alone)));
}

fn parse_type_param_idents(tokens: &[TokenTree], mut i: usize) -> (Vec<Ident>, usize) {
    let mut params = Vec::new();
    let Some(t) = tokens.get(i) else {
        return (params, i);
    };
    if !is_punct(t, '<') {
        return (params, i);
    }
    i += 1;
    let mut depth: usize = 1;
    let mut expecting_param = true;
    let mut prev_dash = false;
    while i < tokens.len() && depth > 0 {
        let mut next_dash = false;
        match &tokens[i] {
            TokenTree::Punct(p) => {
                let c = p.as_char();
                if c == '-' {
                    next_dash = true;
                } else if c == '<' {
                    depth += 1;
                } else if c == '>' && !prev_dash {
                    depth -= 1;
                } else if depth == 1 && c == ',' {
                    expecting_param = true;
                } else if depth == 1 && (c == ':' || c == '=' || c == '\'') {
                    expecting_param = false;
                }
            }
            TokenTree::Ident(id) if depth == 1 && expecting_param => {
                if !is_ident(&tokens[i], "const") {
                    params.push(id.clone());
                }
                expecting_param = false;
            }
            _ => {}
        }
        prev_dash = next_dash;
        i += 1;
    }
    (params, i)
}

fn parse_state_machine(tokens: &[TokenTree]) -> Option<(Ident, Vec<Ident>, Vec<Ident>)> {
    let mut i = 0;
    while i < tokens.len() && is_punct(&tokens[i], '#') {
        i = skip_attr(tokens, i);
    }
    if i < tokens.len() && is_ident(&tokens[i], "pub") {
        i += 1;
        if i < tokens.len()
            && matches!(&tokens[i], TokenTree::Group(g) if g.delimiter() == Delimiter::Parenthesis)
        {
            i += 1;
        }
    }
    let mod_name = match tokens.get(i)? {
        TokenTree::Ident(id) => id.clone(),
        _ => return None,
    };
    i += 1;
    let (type_params, next_i) = parse_type_param_idents(tokens, i);
    i = next_i;
    while i < tokens.len() {
        if let TokenTree::Group(g) = &tokens[i] {
            if g.delimiter() == Delimiter::Brace {
                let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                let fields = parse_sm_fields(&inner);
                return Some((mod_name, type_params, fields));
            }
        }
        i += 1;
    }
    None
}

fn parse_sm_fields(tokens: &[TokenTree]) -> Vec<Ident> {
    let mut i = 0;
    while i + 1 < tokens.len() {
        if is_ident(&tokens[i], "fields") {
            if let TokenTree::Group(g) = &tokens[i + 1] {
                if g.delimiter() == Delimiter::Brace {
                    let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                    return extract_field_names(&inner);
                }
            }
        }
        i += 1;
    }
    Vec::new()
}

fn extract_field_names(tokens: &[TokenTree]) -> Vec<Ident> {
    let mut names = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        while i < tokens.len() && is_punct(&tokens[i], '#') {
            i = skip_attr(tokens, i);
        }
        if i < tokens.len() && is_ident(&tokens[i], "pub") {
            i += 1;
            if i < tokens.len()
                && matches!(&tokens[i], TokenTree::Group(g) if g.delimiter() == Delimiter::Parenthesis)
            {
                i += 1;
            }
        }
        if i >= tokens.len() {
            break;
        }
        if let TokenTree::Ident(id) = &tokens[i] {
            if i + 1 < tokens.len() && is_alone_punct(&tokens[i + 1], ':') {
                names.push(id.clone());
                i += 2;
            } else {
                i += 1;
            }
        } else {
            i += 1;
        }
        let mut angle_depth: usize = 0;
        let mut prev_punct: Option<char> = None;
        while i < tokens.len() {
            match &tokens[i] {
                TokenTree::Punct(p) if p.as_char() == '<' => {
                    angle_depth += 1;
                    prev_punct = Some('<');
                }
                TokenTree::Punct(p) if p.as_char() == '>' => {
                    if !matches!(prev_punct, Some('-') | Some('=')) {
                        angle_depth = angle_depth.saturating_sub(1);
                    }
                    prev_punct = Some('>');
                }
                TokenTree::Punct(p) if p.as_char() == ',' && angle_depth == 0 => {
                    i += 1;
                    break;
                }
                TokenTree::Punct(p) => {
                    prev_punct = Some(p.as_char());
                }
                _ => {
                    prev_punct = None;
                }
            }
            i += 1;
        }
    }
    names
}

fn is_ident(tt: &TokenTree, name: &str) -> bool {
    matches!(tt, TokenTree::Ident(id) if id.to_string() == name)
}

fn is_punct(tt: &TokenTree, ch: char) -> bool {
    matches!(tt, TokenTree::Punct(p) if p.as_char() == ch)
}

fn is_alone_punct(tt: &TokenTree, ch: char) -> bool {
    matches!(tt, TokenTree::Punct(p) if p.as_char() == ch && p.spacing() == Spacing::Alone)
}

fn is_verifier_attr(tokens: &[TokenTree], idx: usize) -> bool {
    if idx + 1 >= tokens.len() || !is_punct(&tokens[idx], '#') {
        return false;
    }
    let grp = match &tokens[idx + 1] {
        TokenTree::Group(g) if g.delimiter() == Delimiter::Bracket => g,
        _ => return false,
    };
    let inner: Vec<TokenTree> = grp.stream().into_iter().collect();
    !inner.is_empty() && is_ident(&inner[0], "verifier")
}

fn skip_attr(tokens: &[TokenTree], idx: usize) -> usize {
    if idx + 1 < tokens.len() && is_punct(&tokens[idx], '#') {
        if let TokenTree::Group(g) = &tokens[idx + 1] {
            if g.delimiter() == Delimiter::Bracket {
                return idx + 2;
            }
        }
    }
    idx + 1
}

/// Skip optional `#[...]` attributes (returning kept attribute tokens unless
/// `#[verifier::...]`) and optional `pub` / `pub(...)` visibility prefix.
fn consume_item_prefix(tokens: &[TokenTree], mut i: usize) -> (usize, Vec<TokenTree>) {
    let mut kept = Vec::new();
    while i < tokens.len() && is_punct(&tokens[i], '#') {
        if i + 1 < tokens.len()
            && matches!(&tokens[i + 1], TokenTree::Group(g) if g.delimiter() == Delimiter::Bracket)
        {
            if is_verifier_attr(tokens, i) {
                i = skip_attr(tokens, i);
                continue;
            }
            kept.push(tokens[i].clone());
            kept.push(tokens[i + 1].clone());
            i += 2;
        } else {
            break;
        }
    }
    if i < tokens.len() && is_ident(&tokens[i], "pub") {
        kept.push(tokens[i].clone());
        i += 1;
        if i < tokens.len()
            && matches!(&tokens[i], TokenTree::Group(g) if g.delimiter() == Delimiter::Parenthesis)
        {
            kept.push(tokens[i].clone());
            i += 1;
        }
    }
    (i, kept)
}

/// Returns true if `tokens[i..]` begins a Verus-only item that must be erased
/// completely in normal Rust builds.
fn is_verus_only_item_start(tokens: &[TokenTree], i: usize) -> bool {
    if i >= tokens.len() {
        return false;
    }
    if is_ident(&tokens[i], "spec")
        || is_ident(&tokens[i], "proof")
        || is_ident(&tokens[i], "axiom")
        || is_ident(&tokens[i], "broadcast")
        || is_ident(&tokens[i], "assume_specification")
    {
        return true;
    }
    if (is_ident(&tokens[i], "open")
        || is_ident(&tokens[i], "closed")
        || is_ident(&tokens[i], "uninterp"))
        && i + 1 < tokens.len()
        && is_ident(&tokens[i + 1], "spec")
    {
        return true;
    }
    if is_ident(&tokens[i], "global")
        && i + 1 < tokens.len()
        && (is_ident(&tokens[i + 1], "size_of") || is_ident(&tokens[i + 1], "layout"))
    {
        return true;
    }
    if is_ident(&tokens[i], "invariant")
        && i + 1 < tokens.len()
        && is_ident(&tokens[i + 1], "on")
    {
        return true;
    }
    if is_ident(&tokens[i], "predicate")
        && i + 1 < tokens.len()
        && matches!(&tokens[i + 1], TokenTree::Group(g) if g.delimiter() == Delimiter::Brace)
    {
        return true;
    }
    false
}

/// Skip one complete item ending at `;` or a top-level `{ ... }` group.
fn skip_item(tokens: &[TokenTree], mut i: usize) -> usize {
    while i < tokens.len() {
        match &tokens[i] {
            TokenTree::Punct(p) if p.as_char() == ';' => return i + 1,
            TokenTree::Group(g) if g.delimiter() == Delimiter::Brace => return i + 1,
            _ => i += 1,
        }
    }
    i
}

/// Check if an item head before `{`/`;`/`=`/`:` introduces a `fn` declaration.
fn scan_to_fn(tokens: &[TokenTree], start: usize) -> Option<usize> {
    let mut i = start;
    while i < tokens.len() {
        if is_ident(&tokens[i], "fn") {
            return Some(i);
        }
        match &tokens[i] {
            TokenTree::Group(g) if g.delimiter() == Delimiter::Brace => return None,
            TokenTree::Punct(p) if matches!(p.as_char(), ';' | '=' | ':') => return None,
            _ => i += 1,
        }
    }
    None
}

fn is_fn_spec_kw(tt: &TokenTree) -> bool {
    matches!(
        tt,
        TokenTree::Ident(id)
            if matches!(
                id.to_string().as_str(),
                "requires" | "ensures" | "decreases" | "recommends" | "opens_invariants" | "no_unwind"
            )
    )
}

/// Distinguish an inline predicate block (`==> { ... },`, `if c { ... } else { ... }`)
/// inside a Verus spec clause from the actual function/loop body `{ ... }`.
fn is_spec_brace_expr(tokens: &[TokenTree], i: usize) -> bool {
    if i > 0 {
        match &tokens[i - 1] {
            TokenTree::Punct(p)
                if matches!(
                    p.as_char(),
                    '>' | '=' | '&' | '|' | '!' | '+' | '-' | '*' | '/' | '%' | '<'
                ) =>
            {
                return true;
            }
            TokenTree::Ident(id) if matches!(id.to_string().as_str(), "else" | "in") => {
                return true;
            }
            _ => {}
        }
    }
    if let Some(next) = tokens.get(i + 1) {
        match next {
            TokenTree::Punct(p)
                if matches!(
                    p.as_char(),
                    ',' | '.' | ';' | ')' | ']' | '&' | '|' | '=' | '+' | '-' | '*' | '/' | '%' | '<' | '>' | '!'
                ) =>
            {
                return true;
            }
            TokenTree::Group(g) if g.delimiter() == Delimiter::Brace => return true,
            _ if is_fn_spec_kw(next) || is_ident(next, "where") || is_ident(next, "else") => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn is_loop_spec_kw(tt: &TokenTree) -> bool {
    matches!(
        tt,
        TokenTree::Ident(id)
            if matches!(
                id.to_string().as_str(),
                "invariant" | "invariant_except_break" | "ensures" | "decreases"
            )
    )
}

/// Rewrite `-> (ident: Type)` into `-> Type` while preserving real tuple types
/// like `-> (u64, u64)` or `-> ()`.
fn maybe_rewrite_named_ret(group: &Group) -> Option<Vec<TokenTree>> {
    if group.delimiter() != Delimiter::Parenthesis {
        return None;
    }
    let inner: Vec<TokenTree> = group.stream().into_iter().collect();
    if inner.len() >= 3
        && matches!(&inner[0], TokenTree::Ident(_))
        && is_alone_punct(&inner[1], ':')
    {
        // Transform recursively in case a nested group has verifier attrs.
        return Some(strip_attrs_in_tokens(&inner[2..]));
    }
    None
}

fn strip_attrs_in_group(g: &Group) -> Group {
    let inner: Vec<TokenTree> = g.stream().into_iter().collect();
    let transformed = strip_attrs_in_tokens(&inner);
    let mut ng = Group::new(g.delimiter(), transformed.into_iter().collect());
    ng.set_span(g.span());
    ng
}

fn strip_attrs_in_tokens(tokens: &[TokenTree]) -> Vec<TokenTree> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        if is_verifier_attr(tokens, i) {
            i = skip_attr(tokens, i);
            continue;
        }
        match &tokens[i] {
            TokenTree::Group(g) => out.push(TokenTree::Group(strip_attrs_in_group(g))),
            other => out.push(other.clone()),
        }
        i += 1;
    }
    out
}

fn replace_struct_placeholders(tokens: &[TokenTree]) -> Vec<TokenTree> {
    let mut out = Vec::new();
    for tt in tokens {
        match tt {
            TokenTree::Ident(id) if id.to_string() == "_" => {
                let mut g = Group::new(Delimiter::Parenthesis, TokenStream::new());
                g.set_span(id.span());
                out.push(TokenTree::Group(g));
            }
            TokenTree::Group(g) => {
                let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                let mut ng = Group::new(
                    g.delimiter(),
                    replace_struct_placeholders(&inner).into_iter().collect(),
                );
                ng.set_span(g.span());
                out.push(TokenTree::Group(ng));
            }
            other => out.push(other.clone()),
        }
    }
    out
}

fn transform_fn_params(g: &Group) -> Group {
    let inner: Vec<TokenTree> = g.stream().into_iter().collect();
    let mut out = Vec::new();
    let mut i = 0;
    let mut in_type = false;
    while i < inner.len() {
        if is_verifier_attr(&inner, i) {
            i = skip_attr(&inner, i);
            continue;
        }
        if is_alone_punct(&inner[i], ':') {
            in_type = true;
            out.push(inner[i].clone());
            i += 1;
            continue;
        }
        if is_punct(&inner[i], ',') {
            in_type = false;
            out.push(inner[i].clone());
            i += 1;
            continue;
        }
        if !in_type {
            if let Some((rep, next_i)) = try_erase_wrapper_pat(&inner, i) {
                out.push(rep);
                i = next_i;
                continue;
            }
        }
        match &inner[i] {
            TokenTree::Group(sub) => {
                if !in_type {
                    out.push(TokenTree::Group(transform_pat_group(sub)));
                } else {
                    out.push(TokenTree::Group(strip_attrs_in_group(sub)));
                }
            }
            other => out.push(other.clone()),
        }
        i += 1;
    }
    let mut ng = Group::new(g.delimiter(), out.into_iter().collect());
    ng.set_span(g.span());
    ng
}

fn try_erase_wrapper_pat(tokens: &[TokenTree], i: usize) -> Option<(TokenTree, usize)> {
    if i + 1 < tokens.len()
        && (is_ident(&tokens[i], "Ghost") || is_ident(&tokens[i], "Tracked"))
        && matches!(&tokens[i + 1], TokenTree::Group(g) if g.delimiter() == Delimiter::Parenthesis)
    {
        return Some((TokenTree::Ident(Ident::new("_", tokens[i].span())), i + 2));
    }
    None
}

fn transform_pat_tokens(tokens: &[TokenTree]) -> Vec<TokenTree> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        if is_verifier_attr(tokens, i) {
            i = skip_attr(tokens, i);
            continue;
        }
        if let Some((rep, next_i)) = try_erase_wrapper_pat(tokens, i) {
            out.push(rep);
            i = next_i;
            continue;
        }
        match &tokens[i] {
            TokenTree::Group(g) => out.push(TokenTree::Group(transform_pat_group(g))),
            other => out.push(other.clone()),
        }
        i += 1;
    }
    out
}

fn transform_pat_group(g: &Group) -> Group {
    let inner: Vec<TokenTree> = g.stream().into_iter().collect();
    let transformed = transform_pat_tokens(&inner);
    let mut ng = Group::new(g.delimiter(), transformed.into_iter().collect());
    ng.set_span(g.span());
    ng
}

fn push_assume_new(out: &mut Vec<TokenTree>, ident: &TokenTree) {
    let span: Span = ident.span();
    out.push(ident.clone());
    out.push(TokenTree::Punct(Punct::new(':', Spacing::Joint)));
    out.push(TokenTree::Punct(Punct::new(':', Spacing::Alone)));
    out.push(TokenTree::Ident(Ident::new("assume_new", span)));
    out.push(TokenTree::Group(Group::new(Delimiter::Parenthesis, TokenStream::new())));
}

fn transform_fn(tokens: &[TokenTree], prefix_start: usize, fn_kw: usize) -> (usize, Vec<TokenTree>) {
    let mut out = Vec::new();
    // Emit everything from prefix_start up to `fn`, stripping `exec` modifier
    // and verifier attributes.
    let mut i = prefix_start;
    while i < fn_kw {
        if is_verifier_attr(tokens, i) {
            i = skip_attr(tokens, i);
            continue;
        }
        if is_ident(&tokens[i], "exec") {
            i += 1;
            continue;
        }
        out.push(tokens[i].clone());
        i += 1;
    }
    out.push(tokens[fn_kw].clone()); // `fn`
    i = fn_kw + 1;

    // Emit function name and generic parameter list up through parameter `(...)`.
    while i < tokens.len() {
        if is_verifier_attr(tokens, i) {
            i = skip_attr(tokens, i);
            continue;
        }
        match &tokens[i] {
            TokenTree::Group(g) if g.delimiter() == Delimiter::Parenthesis => {
                // Parameter list: strip #[verifier::...] and Ghost/Tracked patterns.
                out.push(TokenTree::Group(transform_fn_params(g)));
                i += 1;
                break;
            }
            TokenTree::Group(g) => {
                out.push(TokenTree::Group(strip_attrs_in_group(g)));
                i += 1;
            }
            other => {
                out.push(other.clone());
                i += 1;
            }
        }
    }

    // Parse return type, `where` clause, and Verus spec clauses until `{ body }` or `;`.
    while i < tokens.len() {
        if is_verifier_attr(tokens, i) {
            i = skip_attr(tokens, i);
            continue;
        }
        // Named return: `-> (res: Type)`
        if i + 2 < tokens.len()
            && is_punct(&tokens[i], '-')
            && is_punct(&tokens[i + 1], '>')
        {
            out.push(tokens[i].clone());
            out.push(tokens[i + 1].clone());
            i += 2;
            if i < tokens.len() {
                if let TokenTree::Group(g) = &tokens[i] {
                    if let Some(rewritten) = maybe_rewrite_named_ret(g) {
                        out.extend(rewritten);
                        i += 1;
                        continue;
                    }
                }
            }
            continue;
        }
        // Spec clauses (`requires`, `ensures`, `decreases`, `recommends`, etc.):
        // skip up to `where`, the function body `{ ... }`, or `;`.
        if is_fn_spec_kw(&tokens[i]) {
            i += 1;
            while i < tokens.len() {
                if is_ident(&tokens[i], "where") || is_punct(&tokens[i], ';') {
                    break;
                }
                if matches!(&tokens[i], TokenTree::Group(g) if g.delimiter() == Delimiter::Brace)
                    && !is_spec_brace_expr(tokens, i)
                {
                    break;
                }
                i += 1;
            }
            continue;
        }
        if is_punct(&tokens[i], ';') {
            out.push(tokens[i].clone());
            return (i + 1, out);
        }
        if let TokenTree::Group(g) = &tokens[i] {
            if g.delimiter() == Delimiter::Brace {
                let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                let mut body_group = Group::new(Delimiter::Brace, transform_block(&inner).into_iter().collect());
                body_group.set_span(g.span());
                out.push(TokenTree::Group(body_group));
                return (i + 1, out);
            }
            out.push(TokenTree::Group(strip_attrs_in_group(g)));
            i += 1;
            continue;
        }
        out.push(tokens[i].clone());
        i += 1;
    }
    (i, out)
}

fn is_assign_eq(tokens: &[TokenTree], i: usize) -> bool {
    let TokenTree::Punct(p) = &tokens[i] else {
        return false;
    };
    if p.as_char() != '=' || p.spacing() != Spacing::Alone {
        return false;
    }
    if i > 0 {
        if let TokenTree::Punct(prev) = &tokens[i - 1] {
            if prev.spacing() == Spacing::Joint && matches!(prev.as_char(), '=' | '!' | '<' | '>') {
                return false;
            }
        }
    }
    true
}

fn transform_exec_static(tokens: &[TokenTree], start: usize) -> (usize, Vec<TokenTree>) {
    let mut out = Vec::new();
    let mut i = start;
    // Skip leading `exec`, keep `static` [and optional `mut`].
    if i < tokens.len() && is_ident(&tokens[i], "exec") {
        i += 1;
    }
    if i < tokens.len() && is_ident(&tokens[i], "static") {
        out.push(tokens[i].clone());
        i += 1;
    }
    while i < tokens.len() {
        if is_verifier_attr(tokens, i) {
            i = skip_attr(tokens, i);
            continue;
        }
        if is_ident(&tokens[i], "ensures") {
            i += 1;
            while i < tokens.len() {
                if is_assign_eq(tokens, i) {
                    break;
                }
                if let TokenTree::Group(g) = &tokens[i] {
                    if g.delimiter() == Delimiter::Brace {
                        let followed_by_semi = tokens.get(i + 1).is_some_and(|t| is_punct(t, ';'));
                        if followed_by_semi || !is_spec_brace_expr(tokens, i) {
                            break;
                        }
                    }
                }
                i += 1;
            }
            continue;
        }
        if is_assign_eq(tokens, i) {
            out.push(tokens[i].clone());
            i += 1;
            while i < tokens.len() {
                if is_verifier_attr(tokens, i) {
                    i = skip_attr(tokens, i);
                    continue;
                }
                match &tokens[i] {
                    TokenTree::Punct(p) if p.as_char() == ';' => {
                        out.push(tokens[i].clone());
                        i += 1;
                        return (i, out);
                    }
                    TokenTree::Group(g) => {
                        out.push(TokenTree::Group(strip_attrs_in_group(g)));
                        i += 1;
                    }
                    other => {
                        out.push(other.clone());
                        i += 1;
                    }
                }
            }
            return (i, out);
        }
        if let TokenTree::Group(g) = &tokens[i] {
            if g.delimiter() == Delimiter::Brace {
                out.push(TokenTree::Punct(Punct::new('=', Spacing::Alone)));
                let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                let mut init_group =
                    Group::new(Delimiter::Brace, transform_block(&inner).into_iter().collect());
                init_group.set_span(g.span());
                out.push(TokenTree::Group(init_group));
                out.push(TokenTree::Punct(Punct::new(';', Spacing::Alone)));
                i += 1;
                if i < tokens.len() && is_punct(&tokens[i], ';') {
                    i += 1;
                }
                return (i, out);
            }
            out.push(TokenTree::Group(strip_attrs_in_group(g)));
            i += 1;
            continue;
        }
        out.push(tokens[i].clone());
        i += 1;
    }
    (i, out)
}

fn transform_items(tokens: &[TokenTree]) -> Vec<TokenTree> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        // Standalone stray semicolon or verifier attr
        if is_verifier_attr(tokens, i) {
            i = skip_attr(tokens, i);
            continue;
        }
        let (body_start, prefix) = consume_item_prefix(tokens, i);
        if body_start >= tokens.len() {
            out.extend(prefix);
            break;
        }
        if is_verus_only_item_start(tokens, body_start) {
            i = skip_item(tokens, body_start);
            continue;
        }
        if body_start + 1 < tokens.len()
            && is_ident(&tokens[body_start], "exec")
            && is_ident(&tokens[body_start + 1], "static")
        {
            out.extend(prefix);
            let (next_i, st_tokens) = transform_exec_static(tokens, body_start);
            out.extend(st_tokens);
            i = next_i;
            continue;
        }
        if body_start + 2 < tokens.len()
            && is_ident(&tokens[body_start], "struct_with_invariants")
            && is_punct(&tokens[body_start + 1], '!')
        {
            if let TokenTree::Group(g) = &tokens[body_start + 2] {
                if matches!(g.delimiter(), Delimiter::Brace | Delimiter::Parenthesis) {
                    let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                    let unwrapped = transform_items(&inner);
                    out.extend(replace_struct_placeholders(&unwrapped));
                    i = body_start + 3;
                    if i < tokens.len() && is_punct(&tokens[i], ';') {
                        i += 1;
                    }
                    continue;
                }
            }
        }
        if let Some(fn_kw) = scan_to_fn(tokens, body_start) {
            out.extend(prefix);
            let (next_i, fn_tokens) = transform_fn(tokens, body_start, fn_kw);
            out.extend(fn_tokens);
            i = next_i;
            continue;
        }
        // Not a `fn` and not a Verus-only item (e.g., `struct`, `enum`, `impl`,
        // `trait`, `mod`, `const`, `type`, `use`, `macro_rules!`).
        let item_out_start = out.len();
        out.extend(prefix);
        i = body_start;
        while i < tokens.len() {
            if is_verifier_attr(tokens, i) {
                i = skip_attr(tokens, i);
                continue;
            }
            match &tokens[i] {
                TokenTree::Punct(p) if p.as_char() == ';' => {
                    out.push(tokens[i].clone());
                    i += 1;
                    break;
                }
                TokenTree::Group(g) if g.delimiter() == Delimiter::Brace => {
                    // Recursively transform `impl`/`trait`/`mod` item containers
                    let is_container = out[item_out_start..].iter().any(|t| {
                        is_ident(t, "impl") || is_ident(t, "trait") || is_ident(t, "mod")
                    });
                    let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                    let transformed = if is_container {
                        transform_items(&inner)
                    } else {
                        strip_attrs_in_tokens(&inner)
                    };
                    let mut ng = Group::new(Delimiter::Brace, transformed.into_iter().collect());
                    ng.set_span(g.span());
                    out.push(TokenTree::Group(ng));
                    i += 1;
                    break;
                }
                TokenTree::Group(g) => {
                    out.push(TokenTree::Group(strip_attrs_in_group(g)));
                    i += 1;
                }
                other => {
                    out.push(other.clone());
                    i += 1;
                }
            }
        }
    }
    out
}

fn is_bare_proof_stmt(tokens: &[TokenTree], i: usize) -> bool {
    if i + 1 >= tokens.len() {
        return false;
    }
    match &tokens[i] {
        TokenTree::Ident(id) => match id.to_string().as_str() {
            "assert" | "assert_by" | "assume" | "reveal" | "reveal_with_fuel" => {
                matches!(&tokens[i + 1], TokenTree::Group(g) if g.delimiter() == Delimiter::Parenthesis)
            }
            "assert_forall_by" => {
                matches!(&tokens[i + 1], TokenTree::Group(g) if g.delimiter() == Delimiter::Brace)
            }
            _ => false,
        },
        _ => false,
    }
}

fn skip_bare_proof_stmt(tokens: &[TokenTree], mut i: usize) -> usize {
    i += 2; // skip ident and (...) or {...}
    if i < tokens.len() && is_ident(&tokens[i], "by") {
        i += 1;
        while i < tokens.len() {
            if is_punct(&tokens[i], ';') {
                return i + 1;
            }
            if matches!(&tokens[i], TokenTree::Group(g) if g.delimiter() == Delimiter::Brace) {
                i += 1;
                if i < tokens.len() && is_punct(&tokens[i], ';') {
                    i += 1;
                }
                return i;
            }
            i += 1;
        }
        return i;
    }
    if i < tokens.len() && is_punct(&tokens[i], ';') {
        return i + 1;
    }
    i
}

fn is_fat_arrow_at(tokens: &[TokenTree], i: usize) -> bool {
    i + 1 < tokens.len() && is_punct(&tokens[i], '=') && is_punct(&tokens[i + 1], '>')
}

fn is_match_body(g: &Group) -> bool {
    if g.delimiter() != Delimiter::Brace {
        return false;
    }
    let inner: Vec<TokenTree> = g.stream().into_iter().collect();
    if inner.is_empty() {
        return true;
    }
    (0..inner.len()).any(|j| is_fat_arrow_at(&inner, j))
}

fn transform_let_head(tokens: &[TokenTree], mut i: usize, out: &mut Vec<TokenTree>) -> usize {
    out.push(tokens[i].clone()); // `let`
    i += 1;
    let mut pat_tokens = Vec::new();
    while i < tokens.len() {
        if is_alone_punct(&tokens[i], ':') || is_alone_punct(&tokens[i], '=') || is_punct(&tokens[i], ';') {
            break;
        }
        if matches!(&tokens[i], TokenTree::Group(g) if g.delimiter() == Delimiter::Brace) {
            // Safety fallback for malformed input
            break;
        }
        pat_tokens.push(tokens[i].clone());
        i += 1;
    }
    out.extend(transform_pat_tokens(&pat_tokens));
    if i < tokens.len() && is_alone_punct(&tokens[i], ':') {
        out.push(tokens[i].clone());
        i += 1;
        while i < tokens.len() && !is_alone_punct(&tokens[i], '=') && !is_punct(&tokens[i], ';') {
            if is_verifier_attr(tokens, i) {
                i = skip_attr(tokens, i);
                continue;
            }
            match &tokens[i] {
                TokenTree::Group(g) => out.push(TokenTree::Group(strip_attrs_in_group(g))),
                other => out.push(other.clone()),
            }
            i += 1;
        }
    }
    i
}

fn transform_match_body(g: &Group) -> Group {
    let tokens: Vec<TokenTree> = g.stream().into_iter().collect();
    let mut out = Vec::new();
    let mut i = 0;
    let mut in_pat = true;
    while i < tokens.len() {
        if is_verifier_attr(&tokens, i) {
            i = skip_attr(&tokens, i);
            continue;
        }
        if in_pat {
            if is_fat_arrow_at(&tokens, i) {
                out.push(tokens[i].clone());
                out.push(tokens[i + 1].clone());
                i += 2;
                in_pat = false;
                continue;
            }
            if is_ident(&tokens[i], "if") {
                out.push(tokens[i].clone());
                i += 1;
                // Transform guard expression until `=>`
                let gstart = i;
                while i < tokens.len() && !is_fat_arrow_at(&tokens, i) {
                    i += 1;
                }
                out.extend(transform_block(&tokens[gstart..i]));
                continue;
            }
            if let Some((rep, next_i)) = try_erase_wrapper_pat(&tokens, i) {
                out.push(rep);
                i = next_i;
                continue;
            }
            match &tokens[i] {
                TokenTree::Group(sub) => out.push(TokenTree::Group(transform_pat_group(sub))),
                other => out.push(other.clone()),
            }
            i += 1;
        } else {
            // Arm body expression up to `,` or block-arm `}`
            let expr_start = i;
            if let TokenTree::Group(sub) = &tokens[i] {
                if sub.delimiter() == Delimiter::Brace {
                    let inner: Vec<TokenTree> = sub.stream().into_iter().collect();
                    let mut ng = Group::new(Delimiter::Brace, transform_block(&inner).into_iter().collect());
                    ng.set_span(sub.span());
                    out.push(TokenTree::Group(ng));
                    i += 1;
                    if i < tokens.len() && is_punct(&tokens[i], ',') {
                        out.push(tokens[i].clone());
                        i += 1;
                        in_pat = true;
                    } else if i < tokens.len()
                        && !matches!(
                            &tokens[i],
                            TokenTree::Punct(p) if matches!(p.as_char(), '.' | '?' | ';' | '+' | '-' | '*' | '/' | '%' | '&' | '|' | '=' | '<' | '>')
                        )
                    {
                        in_pat = true;
                    }
                    continue;
                }
            }
            while i < tokens.len() && !is_punct(&tokens[i], ',') {
                i += 1;
            }
            out.extend(transform_block(&tokens[expr_start..i]));
            if i < tokens.len() && is_punct(&tokens[i], ',') {
                out.push(tokens[i].clone());
                i += 1;
                in_pat = true;
            }
        }
    }
    let mut ng = Group::new(Delimiter::Brace, out.into_iter().collect());
    ng.set_span(g.span());
    ng
}

fn transform_block(tokens: &[TokenTree]) -> Vec<TokenTree> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        if is_verifier_attr(tokens, i) {
            i = skip_attr(tokens, i);
            continue;
        }
        // `proof { ... }` statement / expression block
        if is_ident(&tokens[i], "proof")
            && i + 1 < tokens.len()
            && matches!(&tokens[i + 1], TokenTree::Group(g) if g.delimiter() == Delimiter::Brace)
        {
            i += 2;
            continue;
        }
        // `let tracked ...;` / `let ghost ...;` statement erasure, plus pattern rewriting
        if is_ident(&tokens[i], "let") {
            let is_cond_let = out.last().is_some_and(|t| {
                is_ident(t, "if") || is_ident(t, "while") || is_punct(t, '&')
            });
            if !is_cond_let
                && i + 1 < tokens.len()
                && (is_ident(&tokens[i + 1], "tracked") || is_ident(&tokens[i + 1], "ghost"))
            {
                i += 2;
                while i < tokens.len() && !is_punct(&tokens[i], ';') {
                    i += 1;
                }
                if i < tokens.len() && is_punct(&tokens[i], ';') {
                    i += 1;
                }
                continue;
            }
            i = transform_let_head(tokens, i, &mut out);
            continue;
        }
        // Bare `assert(...)` / `assume(...)` / `reveal(...)` (note `assert!(...)` has `!`, untouched)
        if is_bare_proof_stmt(tokens, i) {
            i = skip_bare_proof_stmt(tokens, i);
            continue;
        }
        // `match scrutinee { arms }`
        if is_ident(&tokens[i], "match") {
            out.push(tokens[i].clone());
            i += 1;
            while i < tokens.len() {
                if let TokenTree::Group(g) = &tokens[i] {
                    if is_match_body(g) {
                        out.push(TokenTree::Group(transform_match_body(g)));
                        i += 1;
                        break;
                    }
                }
                if (is_ident(&tokens[i], "Ghost") || is_ident(&tokens[i], "Tracked"))
                    && i + 1 < tokens.len()
                    && matches!(&tokens[i + 1], TokenTree::Group(g) if g.delimiter() == Delimiter::Parenthesis)
                    && !out.last().is_some_and(|t| is_punct(t, '.'))
                {
                    push_assume_new(&mut out, &tokens[i]);
                    i += 2;
                    continue;
                }
                match &tokens[i] {
                    TokenTree::Group(g) => out.push(TokenTree::Group(transform_group_expr(g))),
                    other => out.push(other.clone()),
                }
                i += 1;
            }
            continue;
        }
        // `loop` / `while` / `for`: strip `invariant` / `ensures` / `decreases` before `{ ... }`
        if is_ident(&tokens[i], "loop")
            || is_ident(&tokens[i], "while")
            || is_ident(&tokens[i], "for")
        {
            out.push(tokens[i].clone());
            i += 1;
            while i < tokens.len() {
                if is_loop_spec_kw(&tokens[i]) {
                    i += 1;
                    while i < tokens.len() {
                        if matches!(&tokens[i], TokenTree::Group(g) if g.delimiter() == Delimiter::Brace)
                        {
                            break;
                        }
                        i += 1;
                    }
                    continue;
                }
                if is_ident(&tokens[i], "let") {
                    i = transform_let_head(tokens, i, &mut out);
                    continue;
                }
                if let TokenTree::Group(g) = &tokens[i] {
                    if g.delimiter() == Delimiter::Brace {
                        let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                        let mut ng = Group::new(Delimiter::Brace, transform_block(&inner).into_iter().collect());
                        ng.set_span(g.span());
                        out.push(TokenTree::Group(ng));
                        i += 1;
                        break;
                    }
                    out.push(TokenTree::Group(transform_group_expr(g)));
                    i += 1;
                    continue;
                }
                out.push(tokens[i].clone());
                i += 1;
            }
            continue;
        }
        // `Ghost(...)` / `Tracked(...)` expression -> `Ghost::assume_new()` / `Tracked::assume_new()`
        if (is_ident(&tokens[i], "Ghost") || is_ident(&tokens[i], "Tracked"))
            && i + 1 < tokens.len()
            && matches!(&tokens[i + 1], TokenTree::Group(g) if g.delimiter() == Delimiter::Parenthesis)
            && !out.last().is_some_and(|t| is_punct(t, '.'))
        {
            push_assume_new(&mut out, &tokens[i]);
            i += 2;
            continue;
        }
        match &tokens[i] {
            TokenTree::Group(g) if g.delimiter() == Delimiter::Brace => {
                let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                let mut ng = Group::new(Delimiter::Brace, transform_block(&inner).into_iter().collect());
                ng.set_span(g.span());
                out.push(TokenTree::Group(ng));
            }
            TokenTree::Group(g) => {
                out.push(TokenTree::Group(transform_group_expr(g)));
            }
            other => out.push(other.clone()),
        }
        i += 1;
    }
    out
}

fn transform_group_expr(g: &Group) -> Group {
    let inner: Vec<TokenTree> = g.stream().into_iter().collect();
    let transformed = transform_block(&inner);
    let mut ng = Group::new(g.delimiter(), transformed.into_iter().collect());
    ng.set_span(g.span());
    ng
}
