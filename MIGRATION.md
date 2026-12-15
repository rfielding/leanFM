# Migrating protocol text

Changes to the session-type language that existing protocols must follow. Each entry says what
to rewrite; the checker refuses the old form.

## `sessions` is now `accept`

A server accepting connections is written `accept`, as in TCP `accept`: each client that connects
to the listener runs one instance of the body.

| Old | New |
| --- | --- |
| `sessions { ... }` | `accept { ... }` |
| `sessions by a.caller { ... }` | `accept by a.caller { ... }` |
| JSON step `{"sessions": [ ... ]}` | `{"accept": [ ... ]}` |

Rewrite a file with:

```sh
sed -i -E 's/\bsessions( by [A-Za-z_][A-Za-z0-9_.]*)? *\{/accept\1 {/g' FILE.leanfm
```

Generated diagrams draw the block with the class `frame accept`. Nothing else changes: the word
session still names one instance, and tool arguments such as `sessions` (how many to simulate)
keep their names.

## TLS on roles (new, nothing to rewrite)

A role that accepts messages may demand TLS: `protocol SignIn (Client, Server tls)` or
`Server mtls`. Without either word no role is verified, as before. The atoms
`(identified receiver)` and `(identified sender)` ask who has verified whom; a secret sent to an
unverified role is `(possibly (and (secret) (not (identified receiver))))`. The JSON form takes
`"transport": {"Server": "tls"}`.
