/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Frobenius and Verschiebung on truncated Witt vectors
-/

import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.Verschiebung
import Mathlib.RingTheory.WittVector.Identities

open WittVector TruncatedWittVector MvPolynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime]

namespace DRWWittVector

def truncVerschiebung {R : Type*} [CommRing R]
    (n : ℕ) (x : TruncatedWittVector p n R) :
    TruncatedWittVector p (n + 1) R :=
  WittVector.truncate (n + 1) (WittVector.verschiebung (x.out))

def truncFrobenius {R : Type*} [CommRing R]
    (n : ℕ) (x : TruncatedWittVector p (n + 1) R) :
    TruncatedWittVector p n R :=
  WittVector.truncate n (WittVector.frobenius (x.out))

omit [Fact (Nat.Prime p)] in
private theorem frobeniusPolyAux_degreeOf_zero (m j : ℕ) (hj : m + 1 < j) :
    (frobeniusPolyAux p m).degreeOf j = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    apply le_antisymm
    · rw [frobeniusPolyAux_eq]
      apply le_trans (degreeOf_sub_le j _ _)
      apply max_le
      · have : (j : ℕ) ≠ m + 1 := by omega
        rw [degreeOf_X_of_ne this]
      · apply le_trans (degreeOf_sum_le j _ _)
        apply Finset.sup_le; intro i hi; rw [Finset.mem_range] at hi
        apply le_trans (degreeOf_sum_le j _ _)
        apply Finset.sup_le; intro k hk; rw [Finset.mem_range] at hk
        have hne : (j : ℕ) ≠ i := by omega
        have hiaux := ih i hi (by omega)
        apply le_trans (degreeOf_mul_le j _ _)
        apply add_nonpos
        · apply le_trans (degreeOf_mul_le j _ _)
          apply add_nonpos
          · exact le_trans (degreeOf_pow_le j _ _) (by rw [degreeOf_X_pow_of_ne p hne]; simp)
          · exact le_trans (degreeOf_pow_le j _ _) (by rw [hiaux]; simp)
        · exact (degreeOf_C ..).le
    · exact zero_le

omit [Fact (Nat.Prime p)] in
private theorem frobeniusPoly_degreeOf_zero (m j : ℕ) (hj : m + 1 < j) :
    (frobeniusPoly p m).degreeOf j = 0 := by
  unfold frobeniusPoly
  apply le_antisymm
  · apply le_trans (degreeOf_add_le j _ _)
    apply max_le
    · have : (j : ℕ) ≠ m := by omega
      rw [degreeOf_X_pow_of_ne p this]
    · apply le_trans (degreeOf_mul_le j _ _)
      apply add_nonpos
      · exact (degreeOf_C ..).le
      · exact (frobeniusPolyAux_degreeOf_zero m j hj).le
  · exact zero_le

theorem frobenius_init_truncate {R : Type*} [CommRing R]
    (n : ℕ) (y : WittVector p R) :
    WittVector.truncate n (WittVector.frobenius (WittVector.init (n + 1) y)) =
    WittVector.truncate n (WittVector.frobenius y) := by
  ext i
  simp only [WittVector.coeff_truncate, WittVector.coeff_frobenius]
  apply MvPolynomial.eval₂_congr
  intro j c hj hc
  have hjlt : j < n + 1 := by
    by_contra hle; push Not at hle
    have hji : j > i.val + 1 := by omega
    have hd := frobeniusPoly_degreeOf_zero (p := p) i.val j hji
    have hdle := hd.le
    have := (degreeOf_le_iff).mp hdle c (Finsupp.mem_support_iff.mpr hc)
    have hjne : c j ≠ 0 := Finsupp.mem_support_iff.mp hj
    omega
  simp only [WittVector.init, WittVector.select]
  simp [WittVector.mk]; omega

theorem truncFV {R : Type*} [CommRing R]
    (n : ℕ) (x : TruncatedWittVector p n R) :
    truncFrobenius n (truncVerschiebung n x) = p • x := by
  show WittVector.truncate n
        (WittVector.frobenius
          (WittVector.truncateFun (n + 1) (WittVector.verschiebung x.out)).out)
        = p • x
  rw [WittVector.out_truncateFun, frobenius_init_truncate,
    WittVector.frobenius_verschiebung, map_mul,
    show (WittVector.truncate n : _ →+* _) x.out = x from TruncatedWittVector.truncateFun_out x,
    mul_comm, nsmul_eq_mul]
  exact congr_arg (· * x) rfl

/-! ## Projection formula: V(a · F(b)) = V(a) · b -/

omit [Fact (Nat.Prime p)] in
theorem init_n_out {R : Type*} [CommRing R]
    {n : ℕ} {a : TruncatedWittVector p n R} :
    WittVector.init n a.out = a.out := by
  ext i
  simp only [WittVector.init, WittVector.select, WittVector.coeff_mk, TruncatedWittVector.out]
  split_ifs with hi
  · rfl
  · rfl

theorem truncV_init {R : Type*} [CommRing R]
    {n : ℕ} (a : TruncatedWittVector p n R) (y : WittVector p R) :
    WittVector.truncate (n + 1)
      (WittVector.verschiebung (a.out * WittVector.init n y)) =
    WittVector.truncate (n + 1)
      (WittVector.verschiebung (a.out * y)) := by
  have hprod : WittVector.init n (a.out * y) =
               WittVector.init n (a.out * WittVector.init n y) := by
    rw [WittVector.init_mul, init_n_out]
  ext ⟨i, hi⟩
  simp only [WittVector.coeff_truncate]
  cases i with
  | zero => simp [WittVector.verschiebung_coeff_zero]
  | succ k =>
    simp only [WittVector.verschiebung_coeff_succ]
    have hk : k < n := by omega
    have h := WittVector.ext_iff.mp hprod k
    simp only [WittVector.init, WittVector.select, WittVector.coeff_mk] at h
    simp only [hk, ite_true] at h
    exact h.symm

theorem truncV_init_arg {R : Type*} [CommRing R]
    {n : ℕ} (x : WittVector p R) :
    WittVector.truncate (n + 1)
      (WittVector.verschiebung (WittVector.init n x)) =
    WittVector.truncate (n + 1)
      (WittVector.verschiebung x) := by
  ext ⟨i, hi⟩
  simp only [WittVector.coeff_truncate]
  cases i with
  | zero => simp [WittVector.verschiebung_coeff_zero]
  | succ k =>
    simp only [WittVector.verschiebung_coeff_succ]
    have hk : k < n := by omega
    simp only [WittVector.init, WittVector.select, WittVector.coeff_mk, hk, ite_true]

omit [Fact (Nat.Prime p)] in
private theorem init_b_out {R : Type*} [CommRing R]
    {n : ℕ} {b : TruncatedWittVector p (n + 1) R} :
    WittVector.init (n + 1) b.out = b.out := by
  ext i
  simp only [WittVector.init, WittVector.select, WittVector.coeff_mk, TruncatedWittVector.out]
  split_ifs with hi
  · rfl
  · rfl

theorem truncVerschiebung_mul_truncFrobenius {R : Type*} [CommRing R]
    (n : ℕ) (a : TruncatedWittVector p n R)
    (b : TruncatedWittVector p (n + 1) R) :
    truncVerschiebung n (a * truncFrobenius n b) =
    truncVerschiebung n a * b := by
  -- Both sides equal truncate (n+1) (V a.out * b.out) when fully expanded.
  --
  -- LHS chain:
  --   truncVerschiebung n (a * truncFrobenius n b)
  -- = truncate (n+1) (V ((a * truncate n (F b.out)).out))
  -- = truncate (n+1) (V (init n (a.out * F b.out)))       [hkey: out of truncated product]
  -- = truncate (n+1) (V (a.out * F b.out))                 [truncV_init_arg: V∘init]
  -- = truncate (n+1) (V a.out * b.out)                     [verschiebung_mul_frobenius]
  --
  -- RHS chain:
  --   truncVerschiebung n a * b
  -- = truncateFun (n+1) ((truncate (n+1) (V a.out)).out * b.out)
  -- = truncateFun (n+1) (init (n+1) (V a.out) * b.out)     [out_truncateFun]
  -- = truncate (n+1) (V a.out * b.out)                     [init_mul + init_n_out + init (n+1) b.out = b.out]
  --
  -- Key lemma: (a * truncate n (F b.out)).out = init n (a.out * F b.out)
  have hkey : (a * WittVector.truncate n (WittVector.frobenius b.out)).out =
              WittVector.init n (a.out * WittVector.frobenius b.out) := by
    -- Unfold Mul on TruncatedWittVector to truncateFun
    show (WittVector.truncateFun n
            (a.out * (WittVector.truncate n (WittVector.frobenius b.out)).out)).out = _
    rw [WittVector.out_truncateFun]
    -- Now inner: (truncate n (F b.out)).out = init n (F b.out)
    -- Need to unfold truncate to truncateFun first
    show init n (a.out * (WittVector.truncateFun n (WittVector.frobenius b.out)).out) = _
    rw [WittVector.out_truncateFun]
    -- Goal: init n (a.out * init n (F b.out)) = init n (a.out * F b.out)
    -- From init_mul: init n (a.out * F b.out) = init n (init n a.out * init n (F b.out))
    -- and init_n_out: init n a.out = a.out
    have h1 := WittVector.init_mul a.out (WittVector.frobenius b.out) n
    rw [h1, init_n_out]
  -- Now chain the equalities
  unfold truncVerschiebung truncFrobenius
  -- Goal: truncate (n+1) (V ((a * truncate n (F b.out)).out)) = truncate (n+1) (V a.out) * b
  rw [hkey, truncV_init_arg, WittVector.verschiebung_mul_frobenius]
  -- Goal: truncate (n+1) (V a.out * b.out) = truncate (n+1) (V a.out) * b
  -- Use map_mul and truncateFun_out to close
  -- Note: b = truncate (n+1) b.out by truncateFun_out, and
  -- truncate (n+1) (V a.out * b.out) = truncate (n+1) (V a.out) * truncate (n+1) b.out by map_mul
  have hmul := map_mul (WittVector.truncate (n + 1)) (WittVector.verschiebung a.out) b.out
  have hb := TruncatedWittVector.truncateFun_out b
  rw [hmul]
  exact congr_arg (WittVector.truncate (n + 1) (WittVector.verschiebung a.out) * ·) hb

/-! ## Standard Witt-vector identities

The following are the key arithmetic identities from Proposition 3.5 of `Short.tex`
needed for the PD-structure on the Verschiebung ideal (Lemma 3.9). -/

namespace DRWVectorIdentities

private theorem nsmul_right_comm' {R : Type*} [CommRing R] (k : ℕ) (a b : R) :
    k • a * b = k • (a * b) := by simp only [nsmul_eq_mul]; ring_nf

private theorem nsmul_mul_nsmul' {R : Type*} [CommRing R] (k l : ℕ) (a : R) :
    k • (l • a) = (k * l) • a := by simp only [nsmul_eq_mul]; ring_nf; simp [mul_comm]

/-- Proposition 3.5(iv) of `Short.tex`: `V(x) · V(y) = p · V(x · y)`.

This is the key identity relating the product of two Verschiebung elements
to the Verschiebung of the product, via the projection formula
`V(x·F(y)) = V(x)·y` and `FV = p`. -/
theorem verschiebung_mul_verschiebung {R : Type*} [CommRing R]
    (x y : WittVector p R) :
    WittVector.verschiebung x * WittVector.verschiebung y =
      p • WittVector.verschiebung (x * y) := by
  rw [← WittVector.verschiebung_mul_frobenius x (WittVector.verschiebung y)]
  rw [WittVector.frobenius_verschiebung]
  rw [show x * (y * ↑p) = p • (x * y) from by ring]
  rw [map_nsmul WittVector.verschiebung p (x * y)]

/-- Proposition 3.5(v) of `Short.tex`: `(Vξ)ʳ = p^{r-1} · V(ξʳ)` for `r ≥ 1`.

Proved by induction on `r` using `verschiebung_mul_verschiebung` for the step. -/
theorem verschiebung_pow {R : Type*} [CommRing R]
    (x : WittVector p R) (r : ℕ) (hr : r ≥ 1) :
    WittVector.verschiebung x ^ r =
      (p ^ (r - 1) : ℕ) • WittVector.verschiebung (x ^ r) := by
  suffices h : ∀ m, m ≥ 1 → m ≤ r →
      WittVector.verschiebung x ^ m =
        (p ^ (m - 1) : ℕ) • WittVector.verschiebung (x ^ m) from h r hr le_rfl
  clear hr
  intro m hm hle
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [pow_zero, one_smul, pow_one]
    | succ m =>
      rw [pow_succ (WittVector.verschiebung x) (m + 1)]
      have ih_val := ih (by omega) (by omega)
      rw [ih_val, nsmul_right_comm', verschiebung_mul_verschiebung, nsmul_mul_nsmul']
      simp [pow_succ, mul_comm]

end DRWVectorIdentities

end DRWWittVector

-- Aliases in the TruncatedWittVector namespace for use by FVProComplex
namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime]

noncomputable def truncFrobenius {R : Type*} [CommRing R]
    (n : ℕ) (x : TruncatedWittVector p (n + 1) R) :
    TruncatedWittVector p n R :=
  WittVector.truncate n (WittVector.frobenius (x.out))

noncomputable def truncVerschiebung {R : Type*} [CommRing R]
    (n : ℕ) (x : TruncatedWittVector p n R) :
    TruncatedWittVector p (n + 1) R :=
  WittVector.truncate (n + 1) (WittVector.verschiebung (x.out))

end TruncatedWittVector
