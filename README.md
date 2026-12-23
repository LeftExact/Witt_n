# Frobenius and Verschiebung on truncated Witt vectors in Lean 4

[![Lean Action CI](https://github.com/LeftExact/Witt_n/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/LeftExact/Witt_n/actions/workflows/lean_action_ci.yml)

> This is a small personal experiment, not a library. Its contents were later extended in [dRW_LZ](https://github.com/LeftExact/dRW_LZ). For a more complete treatment, see [Tau Ceti](#similar-work).
>
> I do **NOT** recommend forking this repository.

A Lean 4 formalization, built on Mathlib, of the Frobenius and Verschiebung maps on truncated `p`-typical Witt vectors, for an arbitrary commutative ring.
It proves `FV = p` and the projection formula `V(a · F(b)) = V(a) · b` at finite level, and the product and power formulas for `V` on the full Witt vectors.

## Main results

### Mathematical setting

Let `p` be a prime and `R` a commutative ring. Write `W(R)` for the `p`-typical Witt vectors and `Wₙ(R)` for the truncated ones, which are Mathlib's `WittVector p R` and `TruncatedWittVector p n R`.
`R` is not assumed to have characteristic `p`. Therefore Frobenius lowers the length by one:

```
F : Wₙ₊₁(R) → Wₙ(R),    V : Wₙ(R) → Wₙ₊₁(R).
```

The reason is that the coordinate `i` of `F(x)` involves the coordinates `0, …, i+1` of `x`.

### The statements

```lean
import Witt_n.TruncatedFV

open DRWWittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

-- `F(V(x)) = p · x` in `Wₙ(R)`
example (n : ℕ) (x : TruncatedWittVector p n R) :
    truncFrobenius n (truncVerschiebung n x) = p • x :=
  truncFV n x

-- `V(a · F(b)) = V(a) · b` in `Wₙ₊₁(R)`
example (n : ℕ) (a : TruncatedWittVector p n R) (b : TruncatedWittVector p (n + 1) R) :
    truncVerschiebung n (a * truncFrobenius n b) = truncVerschiebung n a * b :=
  truncVerschiebung_mul_truncFrobenius n a b
```

On truncated Witt vectors, in the namespace `DRWWittVector`:

| Content | Lean |
| --- | --- |
| The maps `F` and `V` | `truncFrobenius`, `truncVerschiebung` |
| `F(V(x)) = p · x` | `truncFV` |
| `V(a · F(b)) = V(a) · b` | `truncVerschiebung_mul_truncFrobenius` |

On the full Witt vectors, in the namespace `DRWWittVector.DRWVectorIdentities`:

| Content | Lean |
| --- | --- |
| `V(x) · V(y) = p · V(x · y)` | `verschiebung_mul_verschiebung` |
| `V(x)^r = p^(r-1) · V(x^r)` for `r ≥ 1` | `verschiebung_pow` |

The last two are used for the divided powers on the Verschiebung ideal in [dRW_LZ](https://github.com/LeftExact/dRW_LZ).

## The construction

Both maps are defined by lifting to `W(R)`, applying Mathlib's operator, and truncating.
The lift `Wₙ(R) → W(R)` is Mathlib's `TruncatedWittVector.out`, which fills up with zeros. It is not additive, so the identities do not follow formally from those on `W(R)`.
One has to show that the choice of lift does not matter after truncation.

1. **Frobenius.** The polynomial that gives the coordinate `i` of `F` does not involve the variables `j > i+1`. This is proved by induction from the recursive definition of Mathlib's `frobeniusPoly`. Hence the first `n` coordinates of `F(y)` only depend on the first `n+1` coordinates of `y` (`frobenius_init_truncate`).
2. **Verschiebung.** `V` shifts the coordinates, so the first `n+1` coordinates of `V(x)` only depend on the first `n` coordinates of `x` (`truncV_init_arg`, `truncV_init`).
3. **The identities.** With 1 and 2, `truncFV` and `truncVerschiebung_mul_truncFrobenius` reduce to Mathlib's `frobenius_verschiebung` and `verschiebung_mul_frobenius` on `W(R)`.
4. **Products and powers of `V`.** By the projection formula and `FV = p`, one has `V(x) · V(y) = V(x · F(V(y))) = p · V(x · y)`. The power formula follows by induction on `r`.

## Not formalized

* `F` and `V` are plain functions here. It is not proved that `F` is a ring homomorphism and that `V` is additive on `Wₙ(R)`.
* Compatibility of `F` and `V` with the restriction maps `Wₘ(R) → Wₙ(R)` and with ring homomorphisms `R → S`.

## Repository layout

| Path | Content |
| --- | --- |
| `Witt_n/TruncatedFV.lean` | All definitions and proofs |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Build configuration with fixed versions |

## Similar work

This project was first pushed to GitHub on 27 August 2026. The dates below say when each file was first added to its public repository.

**At the time of my construction, the Tau Ceti files listed below were not available, and Mathlib did not define Frobenius and Verschiebung on truncated Witt vectors.**
The repository ybenmeur/dieudonne already contained its versions of the two maps.

- **Mathlib** has the ring [`TruncatedWittVector`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/RingTheory/WittVector/Truncated.lean) (28 June 2023) and its truncation maps. It has Frobenius and Verschiebung on the full Witt vectors (both 27 June 2023), with the [identities](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/RingTheory/WittVector/Identities.lean) `FV = p` and `V(x · F(y)) = V(x) · y` (27 June 2023). This repository builds on these files. As of 23 December 2026, Mathlib's Witt vector files do not define the two operators on `TruncatedWittVector`.
- **Tau Ceti** (3 December 2026) defines the same two maps for every commutative ring, in [`Truncated/Frobenius.lean`](https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/RingTheory/WittVector/Truncated/Frobenius.lean) and [`Truncated/Verschiebung.lean`](https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/RingTheory/WittVector/Truncated/Verschiebung.lean). There `F` is a ring homomorphism and `V` an additive homomorphism. Both truncated identities above are proved, together with compatibility with restriction and base change, and iterates of `V`. The two identities on `W(R)` are in [`Frobenius/Basic.lean`](https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/RingTheory/WittVector/Frobenius/Basic.lean), since 6 December 2026. It is the better choice for further work.
- **[ybenmeur/dieudonne](https://github.com/ybenmeur/dieudonne/tree/master/Dieudonne/WittVector/Truncated)** (the two maps on 8 May 2026, their identities on 5 June 2026) defines the same `V` as an additive homomorphism, and develops both operators functorially. Its Frobenius keeps the length, `Wₙ(R) → Wₙ(R)`, and is induced by the Frobenius of `R` when `p = 0` in `R`.

## Building

Requires [elan](https://github.com/leanprover/elan). The configuration pins

* Lean `leanprover/lean4:v4.34.0-rc2` (`lean-toolchain`);
* Mathlib [`c8de5d090adcfc9b5a17fa4610cc8ff9874e83a6`](https://github.com/leanprover-community/mathlib4/commit/c8de5d090adcfc9b5a17fa4610cc8ff9874e83a6), of 27 August 2026 (`lakefile.toml` and `lake-manifest.json`).

From the repository root:

```bash
lake exe cache get   # download prebuilt Mathlib
lake build           # builds the library Witt_n
```

The code does not compile against the Mathlib of 18 December 2026.

## Development

The mathematical design of the formalization is by Fei Ren.
The Lean code was written with the AI coding tool Freebuff (formerly Codebuff), using the models available to it at the time, under the author's direction, and checked by the Lean compiler.

## How to cite

```bibtex
@software{Ren_Witt_n,
  author = {Fei Ren},
  title  = {Frobenius and {Verschiebung} on truncated {Witt} vectors in {Lean} 4},
  year   = {2026},
  url    = {https://github.com/LeftExact/Witt_n}
}
```

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
