module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin Ho Lee, Emanuele Viola, "Pseudorandom
   bits for non-commutative programs", arXiv:2506.01832, https://arxiv.org/abs/2506.01832.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.KWiseIndependent
public import CslibFrontier.Probability.SmallBias
public import CslibFrontier.Probability.SmallBias.Powering
public import Papers.arxiv_2506_01832.Defs
import CslibFrontier.Foundations.FieldTheory.Finite.Subfield
import CslibFrontier.Probability.SmallBias.AlmostIndependent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-bias spaces, almost `k`-wise independence, `k`-wise hashes, and tail bounds

This module provides the pseudorandomness primitives used across Sections 2, 4, 5, 6, 7, and 8
of Chin Ho Lee and Emanuele Viola, *Pseudorandom bits for non-commutative programs*
(`arXiv:2506.01832`), built directly on `CslibFrontier.Probability.SmallBias` and
`CslibFrontier.Probability.KWiseIndependent`:

* `IsAlmostKWiseIndep` and `IsAlmostKWiseBernoulli`: `δ`-almost `k`-wise independence for uniform
  and `p`-biased bit strings.
* `exists_kWiseSmallBias_generator` and `exists_almostKWiseIndep_generator`: explicit
  BCH/Vandermonde composition with `Cslib.BitString.powering` achieving `k`-wise `γ`-bias and
  `δ`-almost `k`-wise independence with seed length `O(k + log(1 / δ) + log log n)`.
* `exists_kWiseIndependentHash`: explicit `k`-wise independent hash families `Fin n → BitString b`
  via degree-`< k` polynomials over `GF(2^r)` (Vadhan Cor. 3.34), using
  `Cslib.Probability.isKWiseIndependentHash_of_surjective`.
* `claim_almost_indept_w_marginals` (`claim:almost-indept-w-marginals`, MRT19 Claim 3.7):
  `δ`-almost `k`-wise independent `2^(-r)`-biased bit strings via `r`-wise ANDs of almost
  `(k * r)`-wise uniform bits.
* `counterexample_literal_k_wise_tail` and `lem_k_wise_tail` (`lem:k-wise-tail`):
  a compiling counterexample showing why the literal exponent `t` in `(O(t / μ))^t` fails for
  `t = 2, γ = 0` (pairwise independent parities over `𝔽₂^m`), together with the repaired
  Bellare–Rompel / Lee–Viola moment tail bound `(C t (μ + t) / a²)^(t/2) + (2 ℓ / a)^t γ`.
* `claim_bias_conditioning` (`claim:bias-conditioning`): conditioning an `ε`-biased distribution on
  `S` yields a `(2^(|S| + 1) ε)`-biased distribution on `Sᶜ`.
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators Cslib.Probability.PMF

/-! ### Almost `k`-wise independence definitions -/

/-- A distribution `D` on `BitString n` is `δ`-almost `k`-wise independent (uniform marginals) if
every restriction to `T : Finset (Fin n)` with `#T ≤ k` is within statistical distance `δ` of
uniform. -/
@[expose] def IsAlmostKWiseIndep (k : ℕ) (δ : ℝ) {n : ℕ} (D : PMF (BitString n)) : Prop :=
  ∀ T : Finset (Fin n), T.card ≤ k →
    dist (D.map T.restrict) (PMF.uniformOfFintype (T → Bool)) ≤ δ

/-- A distribution `T` on `BitString n` is `δ`-almost `k`-wise independent with marginal `p` if
every restriction to `S : Finset (Fin n)` with `#S ≤ k` is within statistical distance `δ` of the
restriction of `bernoulliBits n p`. -/
@[expose] def IsAlmostKWiseBernoulli (k : ℕ) (p δ : ℝ) {n : ℕ} (D : PMF (BitString n)) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ k →
    dist (D.map S.restrict) ((bernoulliBits n p).map S.restrict) ≤ δ

/-- Every `k`-wise `γ`-biased distribution is `(√(2 ^ k) * γ / 2)`-almost `k`-wise independent. -/
theorem isAlmostKWiseIndep_of_isKWiseSmallBias {n k : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {D : PMF (BitString n)} (hD : IsKWiseSmallBias k γ D) :
    IsAlmostKWiseIndep k (Real.sqrt ((2 : ℝ) ^ k) * γ / 2) D := by
  intro T hT
  have h := hD.dist_map_restrict_le hT
  refine h.trans ?_
  have h1 : (2 : ℝ) ^ T.card - 1 ≤ (2 : ℝ) ^ k := by
    have hpow : (2 : ℝ) ^ T.card ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) hT
    linarith
  have hsqrt : Real.sqrt ((2 : ℝ) ^ T.card - 1) ≤ Real.sqrt ((2 : ℝ) ^ k) :=
    Real.sqrt_le_sqrt h1
  gcongr

/-! ### Explicit BCH / Vandermonde `k`-wise small-bias and almost `k`-wise independent PRGs -/

/-- Any subset of at most `k` columns of the Vandermonde matrix `(α i ^ j)` over a field `F` of
characteristic `2` is linearly independent over `𝔽₂` (in fact over `F`). -/
private theorem vandermonde_sum_ne_zero {F : Type*} [Field F] {n k : ℕ}
    (α : Fin n ↪ F) {S : Finset (Fin n)} (hS : S.Nonempty) (hSk : S.card ≤ k) :
    ∃ r : Fin k, ∑ i ∈ S, α i ^ (r : ℕ) ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  -- Every polynomial `P` of degree `< #S` satisfies `∑ i ∈ S, P.eval (α i) = 0`.
  have hpoly : ∀ P : Polynomial F, P.natDegree < S.card →
      ∑ i ∈ S, P.eval (α i) = 0 := by
    intro P hdeg
    rw [Polynomial.as_sum_range_C_mul_X_pow P]
    have heval : ∀ i ∈ S,
        (∑ r ∈ Finset.range (P.natDegree + 1),
          Polynomial.C (P.coeff r) * Polynomial.X ^ r).eval (α i) =
        ∑ r ∈ Finset.range (P.natDegree + 1), P.coeff r * α i ^ r := fun i _ => by
      change Polynomial.evalRingHom (α i) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp
    rw [Finset.sum_congr rfl heval, Finset.sum_comm]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hrk : r < k := lt_of_lt_of_le (by omega) hSk
    rw [← Finset.mul_sum, hall ⟨r, hrk⟩, mul_zero]
  obtain ⟨i₀, hi₀⟩ := hS
  -- Choose the Lagrange polynomial `P(X) = ∏_{i ∈ S \ {i₀}} (X - α i)` of degree `#S - 1 < #S`.
  let P : Polynomial F := ∏ i ∈ S.erase i₀, (Polynomial.X - Polynomial.C (α i))
  have hdeg : P.natDegree < S.card := by
    have hle : P.natDegree ≤ (S.erase i₀).card := by
      refine (Polynomial.natDegree_prod_le (S.erase i₀)
        (fun i => Polynomial.X - Polynomial.C (α i))).trans ?_
      simp
    have hcard : (S.erase i₀).card = S.card - 1 := Finset.card_erase_of_mem hi₀
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
    omega
  have hzero := hpoly P hdeg
  have hval : ∑ i ∈ S, P.eval (α i) = P.eval (α i₀) := by
    rw [Finset.sum_eq_single i₀]
    · intro i hi hne
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hi⟩) (sub_self _)
    · intro h; exact absurd hi₀ h
  rw [hval] at hzero
  simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Finset.prod_eq_zero_iff] at hzero
  obtain ⟨i, hi, heq⟩ := hzero
  have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
  exact hne (α.injective (sub_eq_zero.mp heq).symm)

/-- Explicit `k`-wise `γ`-biased generator on `BitString n` via BCH / Vandermonde composition with
`Cslib.BitString.powering`: for any `n, k, r` with `r ≥ 1`, there is a map
`g : BitString (2 * r) → BitString n` whose image of uniform bits is `k`-wise
`((k * max 1 (Nat.clog 2 (n + 1)) - 1) / 2 ^ r)`-biased. -/
theorem exists_kWiseSmallBias_generator (n k r : ℕ) (hr : 1 ≤ r) :
    ∃ g : BitString (2 * r) → BitString n,
      IsKWiseSmallBias k (((k * max 1 (Nat.clog 2 (n + 1)) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ r)
        (genDist g) := by
  classical
  let d : ℕ := max 1 (Nat.clog 2 (n + 1))
  have hd_pos : d ≠ 0 := by omega
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 d) := Fintype.ofFinite _
  have hF : Fintype.card (GaloisField 2 d) = 2 ^ d := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 d hd_pos
  obtain ⟨bits⟩ := Cslib.nonempty_addEquiv_bitString (K := GaloisField 2 d) hF
  have hn_le : n ≤ Fintype.card (GaloisField 2 d) := by
    rw [hF]
    have hlog : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (b := 2) (by decide) (n + 1)
    have hpow : 2 ^ Nat.clog 2 (n + 1) ≤ 2 ^ d :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    omega
  have hfin_le : Fintype.card (Fin n) ≤ Fintype.card (GaloisField 2 d) := by simpa using hn_le
  obtain ⟨α⟩ := Function.Embedding.nonempty_of_card_le hfin_le
  let eKD : Fin k × Fin d ≃ Fin (k * d) := finProdFinEquiv
  let C : Fin n → BitString (k * d) := fun i idx =>
    let p := eKD.symm idx
    bits (α i ^ (p.1 : ℕ)) p.2
  have hlin : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ k → ∑ i ∈ S, C i ≠ 0 := by
    intro S hS hSk hsum
    obtain ⟨j, hj⟩ := vandermonde_sum_ne_zero α hS hSk
    have hbits_ne : bits (∑ i ∈ S, α i ^ (j : ℕ)) ≠ 0 := fun hb =>
      hj ((map_eq_zero_iff bits bits.injective).mp hb)
    have hbits_ex : ∃ l : Fin d, bits (∑ i ∈ S, α i ^ (j : ℕ)) l ≠ false := by
      by_contra hall
      push Not at hall
      apply hbits_ne
      funext l
      exact hall l
    obtain ⟨l, hl⟩ := hbits_ex
    have hidx := congrFun hsum (eKD (j, l))
    simp only [Finset.sum_apply, C, Equiv.symm_apply_apply, Pi.zero_apply] at hidx
    have hmap : bits (∑ i ∈ S, α i ^ (j : ℕ)) l = ∑ i ∈ S, bits (α i ^ (j : ℕ)) l := by
      rw [map_sum, Finset.sum_apply]
    rw [hmap] at hl
    exact hl hidx
  obtain ⟨g₀, hg₀⟩ :=
    Cslib.BitString.exists_isSmallBias_uniformOfFintype_map (k * d) (by omega : r ≠ 0)
  let g : BitString (2 * r) → BitString n := fun s i => C i ⬝ᵥ g₀ s
  refine ⟨g, ?_⟩
  have hcomp := hg₀.isKWiseSmallBias_map_dotProduct hlin
  have hmap_eq : (genDist g) = ((PMF.uniformOfFintype (BitString (2 * r))).map g₀).map
      (fun x i => C i ⬝ᵥ x) := by
    simp only [genDist_eq_map, uniformBits_eq_uniformOfFintype, PMF.map_comp]
    rfl
  rw [hmap_eq]
  exact hcomp

/-- Explicit `δ`-almost `k`-wise independent bit generator on `BitString n` with seed length
`2 * r = O(k + log(1 / δ) + log log n)`. -/
theorem exists_almostKWiseIndep_generator (n k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    let d := max 1 (Nat.clog 2 (n + 1))
    let r := max 1 ((k + 1) / 2 + Nat.clog 2 (k * d + 1) + Nat.clog 2 (Nat.ceil (1 / δ) + 1) + 1)
    ∃ g : BitString (2 * r) → BitString n, IsAlmostKWiseIndep k δ (genDist g) := by
  intro d r
  have hr : 1 ≤ r := le_max_left _ _
  obtain ⟨g, hg⟩ := exists_kWiseSmallBias_generator n k r hr
  refine ⟨g, fun T hT => ?_⟩
  have hnonneg : (0 : ℝ) ≤ ((k * d - 1 : ℕ) : ℝ) / (2 : ℝ) ^ r := by positivity
  refine (isAlmostKWiseIndep_of_isKWiseSmallBias hnonneg hg T hT).trans ?_
  have hkd_le : ((k * d - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (k * d + 1)) := by
    have h1 : k * d - 1 ≤ k * d + 1 := by omega
    have h2 : k * d + 1 ≤ 2 ^ Nat.clog 2 (k * d + 1) := Nat.le_pow_clog (b := 2) (by decide) _
    exact_mod_cast h1.trans h2
  have hinv_le : 1 / δ ≤ (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil (1 / δ) + 1)) := by
    have h1 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (1 / δ) ≤ 2 ^ Nat.clog 2 (Nat.ceil (1 / δ) + 1) := by
      have := Nat.le_pow_clog (b := 2) (by decide) (Nat.ceil (1 / δ) + 1); omega
    exact h1.trans (by exact_mod_cast h2)
  have hsqrt_le : Real.sqrt ((2 : ℝ) ^ k) ≤ (2 : ℝ) ^ ((k + 1) / 2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hr_ge : (k + 1) / 2 + Nat.clog 2 (k * d + 1) + Nat.clog 2 (Nat.ceil (1 / δ) + 1) ≤ r := by
    dsimp [r]; omega
  have h2r : (2 : ℝ) ^ ((k + 1) / 2) * (2 : ℝ) ^ (Nat.clog 2 (k * d + 1)) *
      (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil (1 / δ) + 1)) ≤ (2 : ℝ) ^ r := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hr_ge
  have hnum : Real.sqrt ((2 : ℝ) ^ k) * ((k * d - 1 : ℕ) : ℝ) * (1 / δ) ≤ (2 : ℝ) ^ r := by
    calc Real.sqrt ((2 : ℝ) ^ k) * ((k * d - 1 : ℕ) : ℝ) * (1 / δ)
        ≤ (2 : ℝ) ^ ((k + 1) / 2) * (2 : ℝ) ^ (Nat.clog 2 (k * d + 1)) *
            (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil (1 / δ) + 1)) := by gcongr
      _ ≤ (2 : ℝ) ^ r := h2r
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_div_assoc', div_le_iff₀ hpow_pos]
  have hprod : Real.sqrt ((2 : ℝ) ^ k) * ((k * d - 1 : ℕ) : ℝ) ≤ δ * (2 : ℝ) ^ r := by
    have hmul := mul_le_mul_of_nonneg_left hnum hδ.le
    have hcancel : δ * (Real.sqrt ((2 : ℝ) ^ k) * ((k * d - 1 : ℕ) : ℝ) * (1 / δ)) =
        Real.sqrt ((2 : ℝ) ^ k) * ((k * d - 1 : ℕ) : ℝ) := by
      field_simp [hδ.ne']
    linarith
  nlinarith [mul_nonneg hδ.le hpow_pos.le]

/-! ### Explicit `k`-wise independent hash families (Vadhan Cor. 3.34) -/

/-- Explicit `k`-wise independent hash family `Fin n → BitString b` with seed length
`k * max b (max 1 (Nat.clog 2 (n + 1)))` bits, constructed via evaluation of degree-`< k`
polynomials over `GF(2^r)` composed with bit truncation. -/
theorem exists_kWiseIndependentHash (n b k : ℕ) :
    let r := max b (max 1 (Nat.clog 2 (n + 1)))
    ∃ h : BitString (k * r) → Fin n → BitString b,
      IsKWiseIndependentHash k h := by
  intro r
  classical
  have hr_pos : r ≠ 0 := by dsimp [r]; omega
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 r
  let _ : Fintype F := Fintype.ofFinite _
  have hF : Fintype.card F = 2 ^ r := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 r hr_pos
  obtain ⟨bits⟩ := Cslib.nonempty_addEquiv_bitString (K := F) hF
  have hn_le : n ≤ Fintype.card F := by
    rw [hF]
    have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (b := 2) (by decide) (n + 1)
    have h2 : 2 ^ Nat.clog 2 (n + 1) ≤ 2 ^ r :=
      Nat.pow_le_pow_right (by norm_num) (by dsimp [r]; omega)
    omega
  obtain ⟨α⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using hn_le : Fintype.card (Fin n) ≤ Fintype.card F)
  have hbr : b ≤ r := le_max_left _ _
  let evalPoly : (Fin k → F) →+ (Fin n → F) :=
    { toFun := fun c i => ∑ j : Fin k, c j * (α i) ^ (j : ℕ)
      map_zero' := by funext i; simp
      map_add' := fun c₁ c₂ => by
        funext i
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib] }
  have hsurj : ∀ T : Finset (Fin n), T.card ≤ k →
      Function.Surjective (fun c : Fin k → F => T.restrict (evalPoly c)) := by
    intro T hTk y
    let L (t : T) : Polynomial F :=
      ∏ s ∈ T.erase t.1,
        Polynomial.C ((α t.1 - α s)⁻¹) * (Polynomial.X - Polynomial.C (α s))
    let P : Polynomial F := ∑ t : T, Polynomial.C (y t) * L t
    have hPdeg : ∀ t : T, (L t).natDegree < k := by
      intro t
      have hle : (L t).natDegree ≤ (T.erase t.1).card := by
        refine (Polynomial.natDegree_prod_le (T.erase t.1) _).trans ?_
        have h1 := Finset.sum_le_card_nsmul (T.erase t.1)
          (fun s => (Polynomial.C ((α t.1 - α s)⁻¹) *
            (Polynomial.X - Polynomial.C (α s))).natDegree)
          1 (fun s _ => (Polynomial.natDegree_mul_le).trans (by simp))
        simpa only [smul_eq_mul, mul_one] using h1
      have hcard : (T.erase t.1).card = T.card - 1 := Finset.card_erase_of_mem t.2
      have hpos : 0 < T.card := Finset.card_pos.mpr ⟨t.1, t.2⟩
      omega
    have hP_deg_lt : ∀ m : ℕ, k ≤ m → P.coeff m = 0 := by
      intro m hm
      change (Polynomial.lcoeff F m) P = 0
      simp only [P, map_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      change (Polynomial.C (y t) * L t).coeff m = 0
      rw [Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hPdeg t) hm), mul_zero]
    refine ⟨fun j => P.coeff j.1, ?_⟩
    funext t
    change ∑ j : Fin k, P.coeff (j : ℕ) * α t.1 ^ (j : ℕ) = y t
    have heval_eq : ∑ j : Fin k, P.coeff (j : ℕ) * α t.1 ^ (j : ℕ) = P.eval (α t.1) := by
      rw [Polynomial.eval_eq_sum_range' (n := k)]
      · exact Fin.sum_univ_eq_sum_range (fun i => P.coeff i * α t.1 ^ i) k
      · by_cases hP0 : P = 0
        · rw [hP0]; simp; have : 0 < T.card := Finset.card_pos.mpr ⟨t.1, t.2⟩; omega
        · by_contra hge
          push Not at hge
          exact Polynomial.leadingCoeff_ne_zero.mpr hP0 (hP_deg_lt P.natDegree hge)
    rw [heval_eq]
    have hPeval : P.eval (α t.1) = ∑ u : T, y u * (L u).eval (α t.1) := by
      change Polynomial.evalRingHom (α t.1) P = _
      simp only [P, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    rw [hPeval, Finset.sum_eq_single t]
    · have hLt : (L t).eval (α t.1) = 1 := by
        simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_X]
        refine Finset.prod_eq_one fun s hs => ?_
        have hne : α t.1 - α s ≠ 0 :=
          sub_ne_zero.mpr (fun heq => (Finset.mem_erase.mp hs).1 (α.injective heq.symm))
        exact inv_mul_cancel₀ hne
      rw [hLt, mul_one]
    · intro u _ hut
      have hLu : (L u).eval (α t.1) = 0 := by
        simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_X]
        have hmem : t.1 ∈ T.erase u.1 :=
          Finset.mem_erase.mpr ⟨fun h => hut (Subtype.ext h.symm), t.2⟩
        exact Finset.prod_eq_zero hmem (by simp)
      rw [hLu, mul_zero]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  have hhash_F : IsKWiseIndependentHash k (fun c : Fin k → F => evalPoly c) :=
    isKWiseIndependentHash_of_surjective evalPoly hsurj
  let trunc : F →+ BitString b :=
    { toFun := fun x j => bits x ⟨j.1, lt_of_lt_of_le j.2 hbr⟩
      map_zero' := by funext j; simp
      map_add' := fun x y => by funext j; simp }
  have htrunc_surj : Function.Surjective trunc := by
    intro v
    let w : BitString r := fun j => if h : j.1 < b then v ⟨j.1, h⟩ else false
    refine ⟨bits.symm w, ?_⟩
    funext j
    simp [trunc, w, j.2]
  have hhash_bits :
      IsKWiseIndependentHash k (fun c : Fin k → F => fun i => trunc (evalPoly c i)) :=
    hhash_F.comp_surjective_addMonoidHom trunc htrunc_surj
  let seedEquiv : BitString (k * r) ≃ (Fin k → F) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
      ((Equiv.curry (Fin k) (Fin r) Bool).trans
        (Equiv.arrowCongr (Equiv.refl (Fin k)) bits.toEquiv.symm))
  exact ⟨fun s i => trunc (evalPoly (seedEquiv s) i), hhash_bits.comp_seedEquiv seedEquiv⟩

/-! ### Claim `claim:almost-indept-w-marginals` (MRT19 Claim 3.7) -/

/-- Helper: the `r`-fold AND of independent uniform bits produces `bernoulliBits n (2 ^ (-r))`. -/
private theorem map_and_uniformBits_eq_bernoulliBits (n r : ℕ) :
    (uniformBits (n * r)).map (fun x (i : Fin n) =>
        decide (∀ j : Fin r, x (finProdFinEquiv (i, j)) = true)) =
      bernoulliBits n ((2 : ℝ) ^ (-(r : ℤ))) := by
  classical
  ext y
  let f : BitString (n * r) → BitString n := fun x i =>
    decide (∀ j : Fin r, x (finProdFinEquiv (i, j)) = true)
  rw [PMF.map_apply]
  have htsum :
      (∑' x : BitString (n * r), if y = f x then uniformBits (n * r) x else 0) =
        ((Finset.univ.filter fun x : BitString (n * r) => f x = y).card : ENNReal) /
          ((2 : ENNReal) ^ (n * r)) := by
    rw [tsum_fintype]
    simp only [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply, Fintype.card_fun,
      Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, eq_comm (a := y)]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  trans ((Finset.univ.filter fun x : BitString (n * r) => f x = y).card : ENNReal) /
      ((2 : ENNReal) ^ (n * r))
  · rw [← htsum]
    exact tsum_congr fun x => by congr 1
  -- Count preimages via the equivalence `BitString (n * r) ≃ (Fin n → BitString r)`
  let e : BitString (n * r) ≃ (Fin n → BitString r) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.curry (Fin n) (Fin r) Bool)
  have hcard :
      (Finset.univ.filter fun x : BitString (n * r) => f x = y).card =
        ∏ i : Fin n, if y i then 1 else 2 ^ r - 1 := by
    have hbij :
        (Finset.univ.filter fun x : BitString (n * r) => f x = y).card =
          (Finset.univ.filter fun u : Fin n → BitString r =>
            ∀ i, (decide (∀ j : Fin r, u i j = true)) = y i).card := by
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        intro i
        have hi := congrFun hx i
        simpa [f, e] using hi
      · intro x₁ _ x₂ _ h; exact e.injective h
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        funext i
        simpa [f, e] using hu i
    rw [hbij]
    let S (i : Fin n) : Finset (BitString r) :=
      Finset.univ.filter fun v : BitString r => decide (∀ j : Fin r, v j = true) = y i
    have hpi :
        (Finset.univ.filter fun u : Fin n → BitString r =>
            ∀ i, (decide (∀ j : Fin r, u i j = true)) = y i) =
          Fintype.piFinset S := by
      ext u; simp [Fintype.mem_piFinset, S]
    rw [hpi, Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hy : y i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hcomp : (S i).card + (Finset.univ.filter fun v : BitString r =>
          ∀ j : Fin r, v j = true).card = 2 ^ r := by
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (BitString r))) (p := fun v => ∀ j : Fin r, v j = true)
        have heq1 :
            (Finset.univ.filter fun v : BitString r => ¬ ∀ j : Fin r, v j = true) = S i := by
          ext v; simp [S, hy]
        rw [heq1, add_comm] at h
        simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
      have hone : (Finset.univ.filter fun v : BitString r => ∀ j : Fin r, v j = true).card = 1 := by
        rw [Finset.card_eq_one]
        exact ⟨fun _ => true, by ext v; simp [funext_iff]⟩
      omega
    · simp only [↓reduceIte]
      rw [Finset.card_eq_one]
      exact ⟨fun _ => true, by ext v; simp [S, hy, funext_iff]⟩
  have hbp := bernoulliBits_apply n ((2 : ℝ) ^ (-(r : ℤ))) y
  rw [hcard, hbp]
  let p : NNReal := ⟨min 1 (max 0 ((2 : ℝ) ^ (-(r : ℤ)))),
    le_min zero_le_one (le_max_left 0 _)⟩
  have hp_eq : p = ((2 : NNReal) ^ r)⁻¹ := by
    ext
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(r : ℤ)) := by positivity
    have h1 : (2 : ℝ) ^ (-(r : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    change min 1 (max 0 ((2 : ℝ) ^ (-(r : ℤ)))) = ((((2 : NNReal) ^ r)⁻¹ : NNReal) : ℝ)
    rw [max_eq_right h0, min_eq_right h1, zpow_neg, zpow_natCast]
    push_cast; rfl
  change ((∏ i : Fin n, if y i then 1 else 2 ^ r - 1 : ℕ) : ENNReal) / (2 : ENNReal) ^ (n * r) =
    ∏ i : Fin n, if y i then (p : ENNReal) else ((1 - p : NNReal) : ENNReal)
  rw [hp_eq]
  have hden : (2 : ENNReal) ^ (n * r) = ∏ _i : Fin n, (2 : ENNReal) ^ r := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [hden, Nat.cast_prod]
  -- Simplify `(∏ i, a i) / (∏ i, 2 ^ r) = ∏ i, a i / 2 ^ r`
  have hdiv_prod :
      (∏ i : Fin n, ((if y i then 1 else 2 ^ r - 1 : ℕ) : ENNReal)) /
        (∏ _i : Fin n, (2 : ENNReal) ^ r) =
      ∏ i : Fin n, (((if y i then 1 else 2 ^ r - 1 : ℕ) : ENNReal) / (2 : ENNReal) ^ r) := by
    rw [div_eq_mul_inv, ENNReal.prod_inv_distrib]
    · rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by rw [div_eq_mul_inv]
    · intro i _ _ _ _; left; exact pow_ne_zero r (by norm_num)
  rw [hdiv_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h2r_ne : ((2 : NNReal) ^ r : NNReal) ≠ 0 := pow_ne_zero r (by norm_num)
  cases y i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hsub : ((1 - ((2 : NNReal) ^ r)⁻¹ : NNReal) : ENNReal) =
        ((2 ^ r - 1 : ℕ) : ENNReal) / (2 : ENNReal) ^ r := by
      have hnn : (1 - ((2 : NNReal) ^ r)⁻¹ : NNReal) =
          ((2 ^ r - 1 : ℕ) : NNReal) / ((2 : NNReal) ^ r) := by
        rw [eq_div_iff h2r_ne, tsub_mul, one_mul, inv_mul_cancel₀ h2r_ne]
        apply NNReal.eq
        simp [NNReal.coe_sub (one_le_pow₀ (by norm_num : (1 : NNReal) ≤ 2))]
      rw [hnn, ENNReal.coe_div h2r_ne, ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat]
    exact hsub.symm
  · simp only [↓reduceIte, Nat.cast_one, one_div]
    rw [ENNReal.coe_inv h2r_ne, ENNReal.coe_pow, ENNReal.coe_ofNat]

/-- **Claim `claim:almost-indept-w-marginals`** (MRT19 Claim 3.7): for any `n, k, r` and `δ > 0`,
there is an explicit generator `g : BitString s → BitString n` with seed length
`s = O(k r + log(1 / δ) + log log(n r))` whose output distribution is `δ`-almost `k`-wise
independent with marginal `2^(-r)` (`bernoulliBits n (2 ^ (-r))`). -/
theorem claim_almost_indept_w_marginals (n k r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    let d := max 1 (Nat.clog 2 (n * r + 1))
    let m := max 1 ((k * r + 1) / 2 + Nat.clog 2 (k * r * d + 1) +
      Nat.clog 2 (Nat.ceil (1 / δ) + 1) + 1)
    ∃ g : BitString (2 * m) → BitString n,
      IsAlmostKWiseBernoulli k ((2 : ℝ) ^ (-(r : ℤ))) δ (genDist g) := by
  intro d m
  obtain ⟨g₀, hg₀⟩ := exists_almostKWiseIndep_generator (n * r) (k * r) hδ
  let andMap : BitString (n * r) → BitString n :=
    fun x i => decide (∀ j : Fin r, x (finProdFinEquiv (i, j)) = true)
  refine ⟨andMap ∘ g₀, fun S hS => ?_⟩
  let SR : Finset (Fin (n * r)) :=
    (S ×ˢ (Finset.univ : Finset (Fin r))).map finProdFinEquiv.toEmbedding
  have hSR_card : SR.card ≤ k * r := by
    rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right r hS
  let locAnd : (SR → Bool) → (S → Bool) := fun u i =>
    decide (∀ j : Fin r, u ⟨finProdFinEquiv (i.1, j),
      Finset.mem_map.mpr ⟨(i.1, j), Finset.mem_product.mpr ⟨i.2, Finset.mem_univ j⟩, rfl⟩⟩ = true)
  have hcomm : S.restrict ∘ andMap = locAnd ∘ SR.restrict := by
    funext x i; rfl
  have hdist_SR : dist ((genDist g₀).map SR.restrict) (PMF.uniformOfFintype (SR → Bool)) ≤ δ :=
    hg₀ SR hSR_card
  have hunif_SR : (uniformBits (n * r)).map SR.restrict = PMF.uniformOfFintype (SR → Bool) := by
    ext u
    rw [PMF.map_apply, tsum_fintype]
    simp only [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply, Fintype.card_fun,
      Fintype.card_bool,
      Fintype.card_fin, Fintype.card_coe, eq_comm (a := u)]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard_filt : (Finset.univ.filter fun x : BitString (n * r) => SR.restrict x = u).card =
        2 ^ (n * r - SR.card) := by
      let e : {x : BitString (n * r) // SR.restrict x = u} ≃
          (({i : Fin (n * r) | i ∉ SR} : Finset _) → Bool) :=
        { toFun := fun x i => x.1 i.1
          invFun := fun v =>
            ⟨fun i => if h : i ∈ SR then u ⟨i, h⟩
                else v ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩,
              by funext i; simp [i.2]⟩
          left_inv := fun ⟨x, hx⟩ => by
            ext i; by_cases h : i ∈ SR
            · simp [h, ← hx]
            · simp [h]
          right_inv := fun v => by
            funext ⟨i, hi⟩
            have hnot : i ∉ SR := (Finset.mem_filter.mp hi).2
            simp [hnot] }
      have h1 : (Finset.univ.filter fun x : BitString (n * r) => SR.restrict x = u).card =
          Fintype.card {x : BitString (n * r) // SR.restrict x = u} := by
        rw [Fintype.card_subtype]
      rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
      congr 1
      have hfilt : (Finset.univ.filter fun i : Fin (n * r) => i ∉ SR) = Finset.univ \ SR := by
        ext i; simp
      rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ SR),
        Finset.card_univ, Fintype.card_fin]
    rw [hcard_filt]
    have hle : SR.card ≤ n * r := by simpa using Finset.card_le_univ SR
    have hpow : (2 : ENNReal) ^ (n * r) =
        (2 : ENNReal) ^ (n * r - SR.card) * (2 : ENNReal) ^ SR.card := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    push_cast
    rw [hpow, ENNReal.mul_inv (Or.inl (pow_ne_zero _ (by norm_num)))
      (Or.inl (ENNReal.pow_ne_top (by norm_num))), ← mul_assoc,
      ENNReal.mul_inv_cancel (pow_ne_zero _ (by norm_num)) (ENNReal.pow_ne_top (by norm_num)),
      one_mul]
  calc dist ((genDist (andMap ∘ g₀)).map S.restrict)
        ((bernoulliBits n ((2 : ℝ) ^ (-(r : ℤ)))).map S.restrict)
      = dist (((genDist g₀).map SR.restrict).map locAnd)
          (((uniformBits (n * r)).map SR.restrict).map locAnd) := by
        rw [← map_and_uniformBits_eq_bernoulliBits n r]
        simp only [genDist_eq_map, PMF.map_comp]
        rfl
    _ ≤ dist ((genDist g₀).map SR.restrict) ((uniformBits (n * r)).map SR.restrict) :=
        Cslib.Probability.PMF.dist_map_le _ _ locAnd
    _ = dist ((genDist g₀).map SR.restrict) (PMF.uniformOfFintype (SR → Bool)) := by
        rw [hunif_SR]
    _ ≤ δ := hdist_SR

/-! ### Lemma `lem:k-wise-tail`: counterexample to literal exponent `t` + true moment bound -/

/-- Counterexample showing that the literal exponent `t` in Lemma `lem:k-wise-tail`
(`Pr[|X - μ| ≥ μ / 2] ≤ (O(t / μ))^t + (O(ℓ / μ))^t γ`) fails even for exact pairwise independence
(`t = 2`, `γ = 0`): for every constant `C > 0`, taking pairwise independent non-zero parities over
`𝔽₂^m` yields `Pr[|∑ X_v - μ| ≥ μ / 2] ≥ 1 / (2 μ + 1) > (C * 2 / μ)^2` for sufficiently large `m`.
-/
theorem counterexample_literal_k_wise_tail (C : ℝ) :
    ∃ (m : ℕ),
      let ℓ : ℕ := 2 ^ m - 1
      let Ω := BitString m
      let idx := {v : BitString m // v ≠ 0}
      let X : idx → Ω → ℝ := fun v a => if v.1 ⬝ᵥ a = true then 1 else 0
      let μ : ℝ := ∑ v : idx, (Fintype.card Ω : ℝ)⁻¹ * ∑ a : Ω, X v a
      (∀ v : idx, (Fintype.card Ω : ℝ)⁻¹ * ∑ a : Ω, X v a = 1 / 2) ∧
      (∀ v₁ v₂ : idx, v₁ ≠ v₂ →
        (Fintype.card Ω : ℝ)⁻¹ * ∑ a : Ω, X v₁ a * X v₂ a = (1 / 2) * (1 / 2)) ∧
      μ = (ℓ : ℝ) / 2 ∧
      (C * 2 / μ) ^ 2 <
        (Fintype.card Ω : ℝ)⁻¹ *
          ((Finset.univ.filter fun a : Ω => |∑ v : idx, X v a - μ| ≥ μ / 2).card : ℝ) := by
  classical
  let M : ℕ := max 4 (Nat.ceil (32 * C ^ 2) + 4)
  refine ⟨M, ?_⟩
  dsimp only
  let Ω := BitString M
  let idx := {v : BitString M // v ≠ 0}
  let X : idx → Ω → ℝ := fun v a => if v.1 ⬝ᵥ a = true then 1 else 0
  have hcardΩ : Fintype.card Ω = 2 ^ M := by simp [Ω]
  have hcardIdx : Fintype.card idx = 2 ^ M - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hsum_sign : ∀ u : BitString M,
      (Fintype.card Ω : ℝ)⁻¹ * ∑ a : Ω, signVal (u ⬝ᵥ a) = if u = 0 then 1 else 0 := by
    intro u
    have h := Cslib.BitString.expect_chi (ι := Fin M) (Finset.univ.filter fun i => u i = true)
    have hchar : ∀ a : Ω,
        chi ℝ (Finset.univ.filter fun i => u i = true) a = signVal (u ⬝ᵥ a) :=
      fun a => (Cslib.BitString.signVal_dotProduct u a).symm
    simp_rw [Fintype.expect_eq_sum_div_card, hchar] at h
    rw [div_eq_inv_mul] at h
    rw [h]
    have hiff : (Finset.univ.filter fun i : Fin M => u i = true) = ∅ ↔ u = 0 := by
      rw [Finset.filter_eq_empty_iff]
      constructor
      · intro hu; funext i; exact Bool.eq_false_iff.mpr (hu (Finset.mem_univ i))
      · intro hu i _ h; rw [hu] at h; exact Bool.false_ne_true h
    simp only [hiff]
  have hmean : ∀ v : idx, (Fintype.card Ω : ℝ)⁻¹ * ∑ a : Ω, X v a = 1 / 2 := by
    intro v
    have hX : ∀ a : Ω, X v a = (1 - signVal (v.1 ⬝ᵥ a)) / 2 := by
      intro a; dsimp [X]; cases v.1 ⬝ᵥ a <;> norm_num [signVal]
    simp_rw [hX, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    have hs := hsum_sign v.1
    simp only [v.2, ↓reduceIte] at hs
    have hsum0 : ∑ a : Ω, signVal (v.1 ⬝ᵥ a) = 0 := by
      have hne : (Fintype.card Ω : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
      exact (mul_eq_zero.mp hs).resolve_left hne
    rw [hsum0, sub_zero]
    have hne : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp [hne]
  have hpair : ∀ v₁ v₂ : idx, v₁ ≠ v₂ →
      (Fintype.card Ω : ℝ)⁻¹ * ∑ a : Ω, X v₁ a * X v₂ a = (1 / 2) * (1 / 2) := by
    intro v₁ v₂ hne
    have hprod : ∀ a : Ω, X v₁ a * X v₂ a =
        (1 - signVal (v₁.1 ⬝ᵥ a) - signVal (v₂.1 ⬝ᵥ a) +
          signVal ((v₁.1 + v₂.1) ⬝ᵥ a)) / 4 := by
      intro a
      have hdot : (v₁.1 + v₂.1) ⬝ᵥ a = xor (v₁.1 ⬝ᵥ a) (v₂.1 ⬝ᵥ a) := by
        rw [add_dotProduct]
        rfl
      dsimp [X]
      rw [hdot]
      cases v₁.1 ⬝ᵥ a <;> cases v₂.1 ⬝ᵥ a <;> norm_num [signVal]
    have hv12 : v₁.1 + v₂.1 ≠ 0 := by
      intro h0
      apply hne
      apply Subtype.ext
      funext i
      have hi : xor (v₁.1 i) (v₂.1 i) = false := congrFun h0 i
      cases hv1 : v₁.1 i <;> cases hv2 : v₂.1 i <;> simp_all
    have hzero : ∀ u : BitString M, u ≠ 0 → ∑ a : Ω, signVal (u ⬝ᵥ a) = 0 := by
      intro u hu
      have hs := hsum_sign u
      simp only [hu, ↓reduceIte] at hs
      exact (mul_eq_zero.mp hs).resolve_left
        (inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero))
    simp_rw [hprod, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hzero v₁.1 v₁.2, hzero v₂.1 v₂.2, hzero _ hv12]
    have hcard_ne : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp [hcard_ne]
    ring
  have hμ : ∑ v : idx, (Fintype.card Ω : ℝ)⁻¹ * ∑ a : Ω, X v a = ((2 ^ M - 1 : ℕ) : ℝ) / 2 := by
    simp_rw [hmean]
    rw [Finset.sum_const, Finset.card_univ, hcardIdx, nsmul_eq_mul]
    ring
  refine ⟨hmean, hpair, hμ, ?_⟩
  rw [hμ]
  have hmem0 : (0 : Ω) ∈ Finset.univ.filter fun a : Ω =>
      |∑ v : idx, X v a - ((2 ^ M - 1 : ℕ) : ℝ) / 2| ≥ ((2 ^ M - 1 : ℕ) : ℝ) / 2 / 2 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum0 : ∑ v : idx, X v 0 = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      have hd : v.1 ⬝ᵥ (0 : BitString M) = false := dotProduct_zero v.1
      simp [X, hd]
    rw [hsum0, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    have hnonneg : (0 : ℝ) ≤ ((2 ^ M - 1 : ℕ) : ℝ) / 2 := by positivity
    linarith
  have hcard_ge1 : (1 : ℝ) ≤
      ((Finset.univ.filter fun a : Ω =>
        |∑ v : idx, X v a - ((2 ^ M - 1 : ℕ) : ℝ) / 2| ≥
          ((2 ^ M - 1 : ℕ) : ℝ) / 2 / 2).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, hmem0⟩
  have hM4 : 4 ≤ M := le_max_left _ _
  have hM_C : 32 * C ^ 2 ≤ (M : ℝ) := by
    have h1 : 32 * C ^ 2 ≤ (Nat.ceil (32 * C ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (32 * C ^ 2) ≤ M := by dsimp [M]; omega
    exact h1.trans (by exact_mod_cast h2)
  have hsub_ge : (2 : ℝ) ^ M / 2 ≤ ((2 ^ M - 1 : ℕ) : ℝ) := by
    have hge1 : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by norm_num)
    rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ M := by
      have : 2 ^ 4 ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM4
      exact_mod_cast this
    linarith
  have hpos_sub : (0 : ℝ) < ((2 ^ M - 1 : ℕ) : ℝ) := by linarith
  have hbound : (C * 2 / (((2 ^ M - 1 : ℕ) : ℝ) / 2)) ^ 2 < ((2 : ℝ) ^ M)⁻¹ := by
    have hlhs : (C * 2 / (((2 ^ M - 1 : ℕ) : ℝ) / 2)) ^ 2 =
        16 * C ^ 2 / ((2 ^ M - 1 : ℕ) : ℝ) ^ 2 := by
      field_simp [hpos_sub.ne']; ring
    rw [hlhs, div_lt_iff₀ (pow_pos hpos_sub 2), inv_mul_eq_div, lt_div_iff₀ h2M_pos]
    have hsq : (2 : ℝ) ^ M * (2 : ℝ) ^ M / 4 ≤ ((2 ^ M - 1 : ℕ) : ℝ) ^ 2 := by
      nlinarith
    have hbig : 64 * C ^ 2 < (2 : ℝ) ^ M := by
      have h4M : ∀ k : ℕ, 4 ≤ k → 4 * k ≤ 2 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ k hk ih => rw [pow_succ]; omega
      have h4Mr : 4 * (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast h4M M hM4
      have hMpos : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
      nlinarith
    nlinarith
  calc (C * 2 / (((2 ^ M - 1 : ℕ) : ℝ) / 2)) ^ 2
      < ((2 : ℝ) ^ M)⁻¹ := hbound
    _ = (Fintype.card Ω : ℝ)⁻¹ * 1 := by rw [hcardΩ, Nat.cast_pow, Nat.cast_ofNat, mul_one]
    _ ≤ (Fintype.card Ω : ℝ)⁻¹ *
          ((Finset.univ.filter fun a : Ω =>
            |∑ v : idx, X v a - ((2 ^ M - 1 : ℕ) : ℝ) / 2| ≥
              ((2 ^ M - 1 : ℕ) : ℝ) / 2 / 2).card : ℝ) := by
        gcongr

/-- Elementary factorial bound: `r ^ r ≤ 3 ^ r * r!`. -/
private theorem pow_self_le_three_pow_mul_factorial (r : ℕ) : r ^ r ≤ 3 ^ r * r.factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hbinom : (r + 1) ^ r ≤ 3 * r ^ r := by
      cases r with
      | zero => simp
      | succ k =>
        have hstep : ((k + 2 : ℝ) / (k + 1 : ℝ)) ^ (k + 1) ≤ 3 := by
          have h1 : (k + 2 : ℝ) / (k + 1 : ℝ) = 1 + 1 / (k + 1 : ℝ) := by
            field_simp; ring
          rw [h1]
          have hexp : (1 + 1 / (k + 1 : ℝ)) ^ (k + 1) ≤ Real.exp 1 := by
            have hle := Real.add_one_le_exp (1 / (k + 1 : ℝ))
            calc (1 + 1 / (k + 1 : ℝ)) ^ (k + 1)
                ≤ (Real.exp (1 / (k + 1 : ℝ))) ^ (k + 1) :=
                  pow_le_pow_left₀ (by positivity) (by linarith) (k + 1)
              _ = Real.exp ((k + 1 : ℝ) * (1 / (k + 1 : ℝ))) := by
                  rw [← Real.exp_nat_mul]; push_cast; rfl
              _ = Real.exp 1 := by
                  congr 1; field_simp
          have he3 : Real.exp 1 ≤ 3 := by
            have := Real.exp_one_lt_d9
            linarith
          exact hexp.trans he3
        have hmul : ((k + 2 : ℝ)) ^ (k + 1) ≤ 3 * ((k + 1 : ℝ)) ^ (k + 1) := by
          rw [div_pow, div_le_iff₀ (by positivity)] at hstep
          exact hstep
        exact_mod_cast hmul
    calc (r + 1) ^ (r + 1)
        = (r + 1) * (r + 1) ^ r := by rw [pow_succ']
      _ ≤ (r + 1) * (3 * r ^ r) := Nat.mul_le_mul_left _ hbinom
      _ ≤ (r + 1) * (3 * (3 ^ r * r.factorial)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
      _ = 3 ^ (r + 1) * (r + 1).factorial := by
          rw [pow_succ', Nat.factorial_succ]; ring

/-- **Repaired Lemma `lem:k-wise-tail`** (Bellare–Rompel / Lee–Viola moment tail bound for
`γ`-almost `2m`-wise independent `[0, 1]`-valued random variables):
if `X : Fin ℓ → Ω → ℝ` takes values in `[0, 1]` with `μ_i = 𝔼_D[X_i]`, `μ = ∑_i μ_i`, and for every
`S : Finset (Fin ℓ)` with `#S ≤ 2 * m` (`m ≥ 1`), the `2m`-fold centered moment on `S` differs from
its independent value by at most `2 * γ` (which holds whenever the joint law on `S` is within
statistical distance `γ` of the product of marginals), then for any `a > 0`:
`Pr_D[|∑_i X_i - μ| ≥ a] ≤ ((6 * m * (μ + m)) / a ^ 2) ^ m + 2 * (ℓ / a) ^ (2 * m) * γ`. -/
theorem lem_k_wise_tail {Ω : Type*} [Fintype Ω] (D : PMF Ω)
    {ℓ m : ℕ} (hm : 1 ≤ m) (X : Fin ℓ → Ω → ℝ)
    (hX0 : ∀ i ω, 0 ≤ X i ω) (hX1 : ∀ i ω, X i ω ≤ 1)
    {γ a : ℝ} (_hγ : 0 ≤ γ) (ha : 0 < a)
    (happrox : ∀ f : Fin (2 * m) → Fin ℓ,
      let p (i : Fin ℓ) := ∑ ω, (D ω).toReal * X i ω
      |(∑ ω, (D ω).toReal * ∏ j : Fin (2 * m), (X (f j) ω - p (f j))) -
        ∏ i ∈ Finset.univ.image f,
          ∑ ω, (D ω).toReal * (X i ω - p i) ^ ((Finset.univ.filter fun j => f j = i).card)| ≤
        2 * γ) :
    let p (i : Fin ℓ) := ∑ ω, (D ω).toReal * X i ω
    let μ := ∑ i : Fin ℓ, p i
    (∑ ω with a ≤ |∑ i : Fin ℓ, X i ω - μ|, (D ω).toReal) ≤
      (6 * (m : ℝ) * (μ + (m : ℝ)) / a ^ 2) ^ m + 2 * ((ℓ : ℝ) / a) ^ (2 * m) * γ := by
  classical
  intro p μ
  have hp0 : ∀ i, 0 ≤ p i := fun i =>
    Finset.sum_nonneg fun ω _ => mul_nonneg ENNReal.toReal_nonneg (hX0 i ω)
  have hp1 : ∀ i, p i ≤ 1 := fun i => by
    calc p i = ∑ ω, (D ω).toReal * X i ω := rfl
      _ ≤ ∑ ω, (D ω).toReal * 1 := Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (hX1 i ω) ENNReal.toReal_nonneg
      _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal]
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun i _ => hp0 i
  have hcent_abs : ∀ i ω, |X i ω - p i| ≤ 1 := fun i ω => by
    rw [abs_le]; constructor <;> linarith [hX0 i ω, hX1 i ω, hp0 i, hp1 i]
  have hcent_mean : ∀ i, ∑ ω, (D ω).toReal * (X i ω - p i) = 0 := by
    intro i
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Cslib.Probability.PMF.sum_toReal, one_mul]
    exact sub_self _
  have hcent_pow : ∀ i (s : ℕ), 2 ≤ s →
      |∑ ω, (D ω).toReal * (X i ω - p i) ^ s| ≤ p i := by
    intro i s hs
    have hpow_le : ∀ ω, |(X i ω - p i) ^ s| ≤ (X i ω - p i) ^ 2 := by
      intro ω
      rw [abs_pow]
      have h1 : |X i ω - p i| ^ s ≤ |X i ω - p i| ^ 2 :=
        pow_le_pow_of_le_one (abs_nonneg _) (hcent_abs i ω) hs
      simpa [sq_abs] using h1
    calc |∑ ω, (D ω).toReal * (X i ω - p i) ^ s|
        ≤ ∑ ω, |(D ω).toReal * (X i ω - p i) ^ s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ω, (D ω).toReal * (X i ω - p i) ^ 2 := Finset.sum_le_sum fun ω _ => by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hpow_le ω) ENNReal.toReal_nonneg
      _ = (∑ ω, (D ω).toReal * (X i ω) ^ 2) - p i ^ 2 := by
          have hsq : ∀ ω, (D ω).toReal * (X i ω - p i) ^ 2 =
              (D ω).toReal * (X i ω) ^ 2 - 2 * p i * ((D ω).toReal * X i ω) +
                (D ω).toReal * p i ^ 2 := fun ω => by ring
          simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
          change (∑ ω, (D ω).toReal * (X i ω) ^ 2) - 2 * p i * p i + p i ^ 2 = _
          ring
      _ ≤ p i := by
          have hsqX : ∑ ω, (D ω).toReal * (X i ω) ^ 2 ≤ p i := Finset.sum_le_sum fun ω _ => by
            have : (X i ω) ^ 2 ≤ X i ω := by nlinarith [hX0 i ω, hX1 i ω]
            exact mul_le_mul_of_nonneg_left this ENNReal.toReal_nonneg
          nlinarith [sq_nonneg (p i)]
  have hmarkov :
      a ^ (2 * m) * (∑ ω with a ≤ |∑ i : Fin ℓ, X i ω - μ|, (D ω).toReal) ≤
        ∑ ω, (D ω).toReal * (∑ i : Fin ℓ, (X i ω - p i)) ^ (2 * m) := by
    rw [Finset.mul_sum]
    calc ∑ ω with a ≤ |∑ i : Fin ℓ, X i ω - μ|, a ^ (2 * m) * (D ω).toReal
        ≤ ∑ ω with a ≤ |∑ i : Fin ℓ, X i ω - μ|,
            (D ω).toReal * (∑ i : Fin ℓ, (X i ω - p i)) ^ (2 * m) := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have haω : a ≤ |∑ i : Fin ℓ, (X i ω - p i)| := by
            simpa [μ, Finset.sum_sub_distrib] using (Finset.mem_filter.mp hω).2
          have hpow : a ^ (2 * m) ≤ (∑ i : Fin ℓ, (X i ω - p i)) ^ (2 * m) := by
            have h1 := pow_le_pow_left₀ ha.le haω (2 * m)
            have h2 : |∑ i : Fin ℓ, (X i ω - p i)| ^ (2 * m) =
                (∑ i : Fin ℓ, (X i ω - p i)) ^ (2 * m) := by
              rw [pow_mul, sq_abs, ← pow_mul]
            linarith
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hpow ENNReal.toReal_nonneg
      _ ≤ ∑ ω, (D ω).toReal * (∑ i : Fin ℓ, (X i ω - p i)) ^ (2 * m) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun ω => ?_
          refine mul_nonneg ENNReal.toReal_nonneg ?_
          rw [pow_mul]; positivity
  have hexpand :
      ∑ ω, (D ω).toReal * (∑ i : Fin ℓ, (X i ω - p i)) ^ (2 * m) =
        ∑ f : Fin (2 * m) → Fin ℓ,
          ∑ ω, (D ω).toReal * ∏ j : Fin (2 * m), (X (f j) ω - p (f j)) := by
    simp_rw [Fintype.sum_pow, Finset.mul_sum]
    exact Finset.sum_comm
  let indepTerm (f : Fin (2 * m) → Fin ℓ) : ℝ :=
    ∏ i ∈ Finset.univ.image f,
      ∑ ω, (D ω).toReal * (X i ω - p i) ^ ((Finset.univ.filter fun j => f j = i).card)
  have hmoment_split :
      ∑ ω, (D ω).toReal * (∑ i : Fin ℓ, (X i ω - p i)) ^ (2 * m) ≤
        (∑ f : Fin (2 * m) → Fin ℓ, |indepTerm f|) + 2 * (ℓ : ℝ) ^ (2 * m) * γ := by
    rw [hexpand]
    have hstep : ∀ f : Fin (2 * m) → Fin ℓ,
        ∑ ω, (D ω).toReal * ∏ j : Fin (2 * m), (X (f j) ω - p (f j)) ≤
          |indepTerm f| + 2 * γ := fun f => by
      have h := (abs_sub_le_iff.mp (happrox f)).1
      linarith [le_abs_self (indepTerm f)]
    calc ∑ f : Fin (2 * m) → Fin ℓ,
            ∑ ω, (D ω).toReal * ∏ j : Fin (2 * m), (X (f j) ω - p (f j))
        ≤ ∑ f : Fin (2 * m) → Fin ℓ, (|indepTerm f| + 2 * γ) :=
          Finset.sum_le_sum fun f _ => hstep f
      _ = (∑ f : Fin (2 * m) → Fin ℓ, |indepTerm f|) + 2 * (ℓ : ℝ) ^ (2 * m) * γ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hindep_bound :
      ∑ f : Fin (2 * m) → Fin ℓ, |indepTerm f| ≤ (6 * (m : ℝ) * (μ + (m : ℝ))) ^ m := by
    let good (f : Fin (2 * m) → Fin ℓ) : Prop :=
      ∀ i ∈ Finset.univ.image f, 2 ≤ (Finset.univ.filter fun j => f j = i).card
    have hzero_bad : ∀ f : Fin (2 * m) → Fin ℓ, ¬ good f → indepTerm f = 0 := by
      intro f hbad
      simp only [good, not_forall, not_le] at hbad
      obtain ⟨i, hi, hlt⟩ := hbad
      have hpos : 0 < (Finset.univ.filter fun j => f j = i).card := by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have h1 : (Finset.univ.filter fun j => f j = i).card = 1 := by omega
      exact Finset.prod_eq_zero hi (by rw [h1]; simpa only [pow_one] using hcent_mean i)
    have hcard_good : ∀ f : Fin (2 * m) → Fin ℓ, good f → (Finset.univ.image f).card ≤ m := by
      intro f hg
      have hsum_fib :
          ∑ i ∈ Finset.univ.image f, (Finset.univ.filter fun j => f j = i).card = 2 * m := by
        have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
          (t := Finset.univ.image f) (fun j _ => Finset.mem_image_of_mem f (Finset.mem_univ j))
        simpa using h.symm
      have hge : 2 * (Finset.univ.image f).card ≤ ∑ i ∈ Finset.univ.image f,
          (Finset.univ.filter fun j => f j = i).card := by
        calc 2 * (Finset.univ.image f).card
            = ∑ _i ∈ Finset.univ.image f, 2 := by simp [mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun i hi => hg i hi
      omega
    have hgood_le : ∀ f : Fin (2 * m) → Fin ℓ, good f →
        |indepTerm f| ≤ ∏ i ∈ Finset.univ.image f, p i := by
      intro f hg
      dsimp only [indepTerm]
      rw [Finset.abs_prod]
      gcongr with i hi
      exact hcent_pow i _ (hg i hi)
    have hsum_S :
        ∑ f : Fin (2 * m) → Fin ℓ, |indepTerm f| ≤
          ∑ r ∈ Finset.range (m + 1),
            ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin ℓ)),
              ((r : ℝ) ^ (2 * m)) * (∏ i ∈ S, p i) := by
      calc ∑ f : Fin (2 * m) → Fin ℓ, |indepTerm f|
          = ∑ f ∈ Finset.univ.filter good, |indepTerm f| := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun f _ => ?_
            split_ifs with h
            · rfl
            · rw [hzero_bad f h, abs_zero]
        _ ≤ ∑ f ∈ Finset.univ.filter good, ∏ i ∈ Finset.univ.image f, p i :=
            Finset.sum_le_sum fun f hf => hgood_le f (Finset.mem_filter.mp hf).2
        _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin ℓ))).filter (fun S => S.card ≤ m),
              ∑ _f ∈ (Finset.univ.filter fun f : Fin (2 * m) → Fin ℓ => Finset.univ.image f = S),
                ∏ i ∈ S, p i := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun f => Finset.univ.image f)
              (t := (Finset.univ : Finset (Finset (Fin ℓ))).filter (fun S => S.card ≤ m))
              (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hcard_good f (Finset.mem_filter.mp hf).2⟩)]
            refine Finset.sum_le_sum fun S _ => ?_
            refine (Finset.sum_le_sum_of_subset_of_nonneg
              (t := Finset.univ.filter fun f : Fin (2 * m) → Fin ℓ => Finset.univ.image f = S) ?_
              (fun _ _ _ => Finset.prod_nonneg fun i _ => hp0 i)).trans_eq ?_
            · intro f hf
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
              exact hf.2
            · refine Finset.sum_congr rfl fun f hf => ?_
              rw [(Finset.mem_filter.mp hf).2]
        _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin ℓ))).filter (fun S => S.card ≤ m),
              ((S.card : ℝ) ^ (2 * m)) * (∏ i ∈ S, p i) := by
            refine Finset.sum_le_sum fun S _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => hp0 i)
            have hle :
                (Finset.univ.filter fun f : Fin (2 * m) → Fin ℓ => Finset.univ.image f = S).card ≤
                S.card ^ (2 * m) := by
              have hsub :
                  (Finset.univ.filter fun f : Fin (2 * m) → Fin ℓ => Finset.univ.image f = S) ⊆
                  Fintype.piFinset (fun _ : Fin (2 * m) => S) := by
                intro f hf
                rw [Fintype.mem_piFinset]
                intro j
                rw [← (Finset.mem_filter.mp hf).2]
                exact Finset.mem_image_of_mem f (Finset.mem_univ j)
              exact (Finset.card_le_card hsub).trans (by simp [Fintype.card_piFinset])
            exact_mod_cast hle
        _ = ∑ r ∈ Finset.range (m + 1),
              ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin ℓ)),
                ((r : ℝ) ^ (2 * m)) * (∏ i ∈ S, p i) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (m + 1))
              (fun S hS => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2))]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            refine Finset.sum_bij (fun S _ => S) ?_ (fun _ _ _ _ h => h) ?_ ?_
            · intro S hS
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
              exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS.2⟩
            · intro S hS
              have hSr : S.card = r := (Finset.mem_powersetCard.mp hS).2
              exact ⟨S, Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hSr⟩, rfl⟩
            · intro S hS
              have hSr : S.card = r := (Finset.mem_filter.mp hS).2
              rw [hSr]
    have hsym : ∀ r : ℕ, (r.factorial : ℝ) *
        (∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin ℓ)), ∏ i ∈ S, p i) ≤ μ ^ r := by
      intro r
      have hfac_eq :
          (r.factorial : ℝ) *
            (∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin ℓ)), ∏ i ∈ S, p i) =
          ∑ f ∈ (Finset.univ.filter fun f : Fin r → Fin ℓ => Function.Injective f),
            ∏ j : Fin r, p (f j) := by
        symm
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter fun f : Fin r → Fin ℓ => Function.Injective f)
          (g := fun f : Fin r → Fin ℓ => Finset.univ.image f)
          (t := Finset.powersetCard r Finset.univ) (fun f hf => Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, by
              rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2]; simp⟩)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hSr : S.card = r := (Finset.mem_powersetCard.mp hS).2
        have hconst : ∀ f ∈ (Finset.univ.filter fun f : Fin r → Fin ℓ =>
            Function.Injective f).filter (fun f => Finset.univ.image f = S),
            ∏ j : Fin r, p (f j) = ∏ i ∈ S, p i := by
          intro f hf
          rw [Finset.mem_filter] at hf
          rw [← hf.2, Finset.prod_image (fun j₁ _ j₂ _ h => (Finset.mem_filter.mp hf.1).2 h)]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard_bij :
            ((Finset.univ.filter fun f : Fin r → Fin ℓ => Function.Injective f).filter
              (fun f => Finset.univ.image f = S)).card = r.factorial := by
          let eS : Fin r ≃ S := (Fintype.equivFinOfCardEq (by simpa using hSr)).symm
          have hbij :
              ((Finset.univ.filter fun f : Fin r → Fin ℓ => Function.Injective f).filter
                (fun f => Finset.univ.image f = S)).card = Fintype.card (Equiv.Perm (Fin r)) := by
            refine Finset.card_bij
              (fun f hf => Equiv.ofBijective (fun j => eS.symm ⟨f j, by
                rw [← (Finset.mem_filter.mp hf).2]
                exact Finset.mem_image_of_mem f (Finset.mem_univ j)⟩)
                ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun j₁ j₂ h => by
                  have h' := congrArg Subtype.val (eS.symm.injective h)
                  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2 h', rfl⟩))
              (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro f₁ hf₁ f₂ hf₂ heq
              funext j
              have hj := congrArg (fun σ : Equiv.Perm (Fin r) => (eS (σ j)).1) heq
              simpa using hj
            · intro σ _
              refine ⟨fun j => (eS (σ j)).1, ?_, ?_⟩
              · rw [Finset.mem_filter, Finset.mem_filter]
                refine ⟨⟨Finset.mem_univ _, fun j₁ j₂ h =>
                  σ.injective (eS.injective (Subtype.ext h))⟩, ?_⟩
                ext x
                simp only [Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨j, rfl⟩; exact (eS (σ j)).2
                · intro hx; exact ⟨σ.symm (eS.symm ⟨x, hx⟩), by simp⟩
              · ext j; simp
          rw [hbij, Fintype.card_perm, Fintype.card_fin]
        exact_mod_cast hcard_bij
      rw [hfac_eq]
      calc ∑ f ∈ Finset.univ.filter (fun f : Fin r → Fin ℓ => Function.Injective f),
              ∏ j : Fin r, p (f j)
          ≤ ∑ f : Fin r → Fin ℓ, ∏ j : Fin r, p (f j) :=
            Finset.sum_le_univ_sum_of_nonneg fun f => Finset.prod_nonneg fun j _ => hp0 (f j)
        _ = (∑ i : Fin ℓ, p i) ^ r := by rw [Fintype.sum_pow]
    refine hsum_S.trans ?_
    have hterm : ∀ r ∈ Finset.range (m + 1),
        ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin ℓ)),
          ((r : ℝ) ^ (2 * m)) * (∏ i ∈ S, p i) ≤
          (3 * (m : ℝ) * μ) ^ r * ((m : ℝ) ^ 2) ^ (m - r) := by
      intro r hr
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [← Finset.mul_sum]
      have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
      have hsum_le : ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin ℓ)), ∏ i ∈ S, p i ≤
          μ ^ r / (r.factorial : ℝ) := (le_div_iff₀' hfac_pos).mpr (hsym r)
      calc (r : ℝ) ^ (2 * m) *
            ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin ℓ)), ∏ i ∈ S, p i
          ≤ (r : ℝ) ^ (2 * m) * (μ ^ r / (r.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ((r : ℝ) ^ r / (r.factorial : ℝ)) * (r : ℝ) ^ (2 * m - r) * μ ^ r := by
            have hpow : (r : ℝ) ^ (2 * m) = (r : ℝ) ^ r * (r : ℝ) ^ (2 * m - r) := by
              rw [← pow_add, Nat.add_sub_cancel' (by omega)]
            rw [hpow]; ring
        _ ≤ (3 : ℝ) ^ r * ((m : ℝ) ^ (2 * m - r)) * μ ^ r := by
            have hr_fac : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ (3 : ℝ) ^ r := by
              rw [div_le_iff₀ hfac_pos]
              exact_mod_cast pow_self_le_three_pow_mul_factorial r
            have hrm_r : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
            have hpow_m : (r : ℝ) ^ (2 * m - r) ≤ (m : ℝ) ^ (2 * m - r) :=
              pow_le_pow_left₀ (Nat.cast_nonneg r) hrm_r _
            gcongr
        _ = (3 * (m : ℝ) * μ) ^ r * ((m : ℝ) ^ 2) ^ (m - r) := by
            rw [mul_pow, mul_pow, ← pow_mul]
            have hexp : 2 * m - r = r + 2 * (m - r) := by omega
            rw [hexp, pow_add]; ring
    calc ∑ r ∈ Finset.range (m + 1),
            ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin ℓ)),
              ((r : ℝ) ^ (2 * m)) * (∏ i ∈ S, p i)
        ≤ ∑ r ∈ Finset.range (m + 1), (3 * (m : ℝ) * μ) ^ r * ((m : ℝ) ^ 2) ^ (m - r) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ r ∈ Finset.range (m + 1),
            (Nat.choose m r : ℝ) * (3 * (m : ℝ) * μ) ^ r * (3 * (m : ℝ) ^ 2) ^ (m - r) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hchoose : (1 : ℝ) ≤ (Nat.choose m r : ℝ) := by
            exact_mod_cast Nat.choose_pos hrm
          have hm3 : ((m : ℝ) ^ 2) ^ (m - r) ≤ (3 * (m : ℝ) ^ 2) ^ (m - r) :=
            pow_le_pow_left₀ (by positivity) (by nlinarith) _
          have h1 : (3 * (m : ℝ) * μ) ^ r * ((m : ℝ) ^ 2) ^ (m - r) ≤
              (3 * (m : ℝ) * μ) ^ r * (3 * (m : ℝ) ^ 2) ^ (m - r) := by gcongr
          calc (3 * (m : ℝ) * μ) ^ r * ((m : ℝ) ^ 2) ^ (m - r)
              ≤ 1 * ((3 * (m : ℝ) * μ) ^ r * (3 * (m : ℝ) ^ 2) ^ (m - r)) := by linarith
            _ ≤ (Nat.choose m r : ℝ) * ((3 * (m : ℝ) * μ) ^ r * (3 * (m : ℝ) ^ 2) ^ (m - r)) :=
                mul_le_mul_of_nonneg_right hchoose (by positivity)
            _ = _ := by ring
      _ = (3 * (m : ℝ) * μ + 3 * (m : ℝ) ^ 2) ^ m := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ (6 * (m : ℝ) * (μ + (m : ℝ))) ^ m := by
          apply pow_le_pow_left₀ (by positivity)
          nlinarith
  have ha2m : (0 : ℝ) < a ^ (2 * m) := pow_pos ha (2 * m)
  rw [← le_div_iff₀' ha2m] at hmarkov
  refine hmarkov.trans ?_
  calc (∑ ω, (D ω).toReal * (∑ i : Fin ℓ, (X i ω - p i)) ^ (2 * m)) / a ^ (2 * m)
      ≤ ((6 * (m : ℝ) * (μ + (m : ℝ))) ^ m + 2 * (ℓ : ℝ) ^ (2 * m) * γ) / a ^ (2 * m) := by
        gcongr
        linarith [hmoment_split, hindep_bound]
    _ = (6 * (m : ℝ) * (μ + (m : ℝ)) / a ^ 2) ^ m + 2 * ((ℓ : ℝ) / a) ^ (2 * m) * γ := by
        rw [add_div, div_pow, div_pow, ← pow_mul]
        ring

/-! ### Claim `claim:bias-conditioning` (Section 8.1) -/

/-- **Claim `claim:bias-conditioning`** (Section 8.1): let `D` be an `ε`-biased distribution on
`BitString n`. For any set `S : Finset (Fin n)` and any fixing `y : S → Bool`, if
`Pr[D_S = y] > 0`, then the conditional distribution of `D` on `Sᶜ` given `D_S = y` is
`(2^(#S + 1) * ε)`-biased. -/
theorem claim_bias_conditioning {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {D : PMF (BitString n)} (hD : IsSmallBias ε D)
    (S : Finset (Fin n)) (y : S → Bool) :
    let probY : ℝ := ∑ x with S.restrict x = y, (D x).toReal
    ∀ T : Finset (Fin n), T.Nonempty → Disjoint T S →
      |∑ x with S.restrict x = y, (D x).toReal * chi ℝ T x| ≤
        (2 : ℝ) ^ (S.card + 1) * ε * probY := by
  classical
  intro probY T hT hdisj
  have hprob_nonneg : 0 ≤ probY := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  by_cases hbig : 1 ≤ (2 : ℝ) ^ (S.card + 1) * ε
  · calc |∑ x with S.restrict x = y, (D x).toReal * chi ℝ T x|
        ≤ ∑ x with S.restrict x = y, |(D x).toReal * chi ℝ T x| := Finset.abs_sum_le_sum_abs _ _
      _ = probY := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_chi, mul_one]
      _ ≤ (2 : ℝ) ^ (S.card + 1) * ε * probY := by nlinarith
  · push Not at hbig
    let yExt : BitString n := fun i => if h : i ∈ S then y ⟨i, h⟩ else false
    have hind : ∀ x : BitString n,
        (if S.restrict x = y then (1 : ℝ) else 0) =
          ((2 : ℝ) ^ S.card)⁻¹ * ∑ S' ∈ S.powerset, chi ℝ S' yExt * chi ℝ S' x := by
      intro x
      have hprod : ∏ i ∈ S, (1 + signVal (yExt i) * signVal (x i)) =
          ∑ S' ∈ S.powerset, chi ℝ S' yExt * chi ℝ S' x := by
        rw [Finset.prod_one_add]
        refine Finset.sum_congr rfl fun S' _ => ?_
        rw [Finset.prod_mul_distrib, chi_eq_prod_signVal, chi_eq_prod_signVal]
      rw [← hprod]
      by_cases hxy : S.restrict x = y
      · simp only [hxy, ↓reduceIte]
        have hterm : ∀ i ∈ S, (1 : ℝ) + signVal (yExt i) * signVal (x i) = 2 := by
          intro i hi
          have hx : x i = y ⟨i, hi⟩ := congrFun hxy ⟨i, hi⟩
          simp only [yExt, hi, ↓reduceDIte, hx]
          cases y ⟨i, hi⟩ <;> norm_num [signVal]
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, inv_mul_cancel₀ (by positivity)]
      · simp only [hxy, ↓reduceIte]
        have hex : ∃ i : Fin n, ∃ hi : i ∈ S, x i ≠ y ⟨i, hi⟩ := by
          by_contra hall
          push Not at hall
          apply hxy
          funext ⟨i, hi⟩
          exact hall i hi
        obtain ⟨i, hi, hne⟩ := hex
        have hzero : (1 : ℝ) + signVal (yExt i) * signVal (x i) = 0 := by
          simp only [yExt, hi, ↓reduceDIte]
          cases hyi : y ⟨i, hi⟩ <;> cases hxi : x i <;> simp_all [signVal]
        rw [Finset.prod_eq_zero hi hzero, mul_zero]
    have hprob_lb : ((2 : ℝ) ^ (S.card + 1))⁻¹ ≤ probY := by
      have hprob_eq : probY =
          ((2 : ℝ) ^ S.card)⁻¹ * ∑ S' ∈ S.powerset, chi ℝ S' yExt * bias D S' := by
        calc probY
            = ∑ x : BitString n, (D x).toReal * (if S.restrict x = y then (1 : ℝ) else 0) := by
              dsimp only [probY]
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
          _ = ∑ x : BitString n, (D x).toReal *
                (((2 : ℝ) ^ S.card)⁻¹ * ∑ S' ∈ S.powerset, chi ℝ S' yExt * chi ℝ S' x) :=
              Finset.sum_congr rfl fun x _ => congrArg _ (hind x)
          _ = ∑ x : BitString n, ∑ S' ∈ S.powerset,
                ((2 : ℝ) ^ S.card)⁻¹ * (chi ℝ S' yExt * ((D x).toReal * chi ℝ S' x)) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← mul_assoc, Finset.mul_sum]
              refine Finset.sum_congr rfl fun S' _ => by ring
          _ = ∑ S' ∈ S.powerset, ∑ x : BitString n,
                ((2 : ℝ) ^ S.card)⁻¹ * (chi ℝ S' yExt * ((D x).toReal * chi ℝ S' x)) :=
              Finset.sum_comm
          _ = ((2 : ℝ) ^ S.card)⁻¹ *
                ∑ S' ∈ S.powerset, chi ℝ S' yExt *
                  (∑ x : BitString n, (D x).toReal * chi ℝ S' x) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun S' _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
          _ = _ := rfl
      rw [hprob_eq]
      have hsplit : ∑ S' ∈ S.powerset, chi ℝ S' yExt * bias D S' =
          1 + ∑ S' ∈ S.powerset.erase ∅, chi ℝ S' yExt * bias D S' := by
        rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset S)]
        simp
      rw [hsplit]
      have hrest : |∑ S' ∈ S.powerset.erase ∅, chi ℝ S' yExt * bias D S'| ≤
          ((2 : ℝ) ^ S.card - 1) * ε := by
        calc |∑ S' ∈ S.powerset.erase ∅, chi ℝ S' yExt * bias D S'|
            ≤ ∑ S' ∈ S.powerset.erase ∅, |chi ℝ S' yExt * bias D S'| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _S' ∈ S.powerset.erase ∅, ε := Finset.sum_le_sum fun S' hS' => by
              rw [abs_mul, abs_chi, one_mul]
              exact hD S' (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS').1)
          _ = ((S.powerset.erase ∅).card : ℝ) * ε := by simp
          _ = ((2 : ℝ) ^ S.card - 1) * ε := by
              rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset S), Finset.card_powerset]
              have hpos : 1 ≤ 2 ^ S.card := Nat.one_le_pow _ 2 (by norm_num)
              rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      have hlb1 : 1 - (2 : ℝ) ^ S.card * ε ≤
          1 + ∑ S' ∈ S.powerset.erase ∅, chi ℝ S' yExt * bias D S' := by
        have := (abs_le.mp hrest).1
        nlinarith
      have hε_half : (2 : ℝ) ^ S.card * ε ≤ 1 / 2 := by
        rw [pow_succ] at hbig; linarith
      calc ((2 : ℝ) ^ (S.card + 1))⁻¹
          = ((2 : ℝ) ^ S.card)⁻¹ * (1 / 2) := by rw [pow_succ]; ring
        _ ≤ ((2 : ℝ) ^ S.card)⁻¹ * (1 - (2 : ℝ) ^ S.card * ε) := by
            gcongr; linarith
        _ ≤ ((2 : ℝ) ^ S.card)⁻¹ * (1 + ∑ S' ∈ S.powerset.erase ∅, chi ℝ S' yExt * bias D S') := by
            gcongr
    have hnum_ub : |∑ x with S.restrict x = y, (D x).toReal * chi ℝ T x| ≤ ε := by
      have hnum_eq :
          ∑ x with S.restrict x = y, (D x).toReal * chi ℝ T x =
            ((2 : ℝ) ^ S.card)⁻¹ * ∑ S' ∈ S.powerset, chi ℝ S' yExt * bias D (T ∪ S') := by
        calc ∑ x with S.restrict x = y, (D x).toReal * chi ℝ T x
            = ∑ x : BitString n, (D x).toReal * chi ℝ T x *
                (if S.restrict x = y then (1 : ℝ) else 0) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
          _ = ∑ x : BitString n, (D x).toReal * chi ℝ T x *
                (((2 : ℝ) ^ S.card)⁻¹ * ∑ S' ∈ S.powerset, chi ℝ S' yExt * chi ℝ S' x) :=
              Finset.sum_congr rfl fun x _ => congrArg _ (hind x)
          _ = ∑ x : BitString n, ∑ S' ∈ S.powerset,
                ((2 : ℝ) ^ S.card)⁻¹ *
                  (chi ℝ S' yExt * ((D x).toReal * (chi ℝ T x * chi ℝ S' x))) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← mul_assoc, Finset.mul_sum]
              refine Finset.sum_congr rfl fun S' _ => by ring
          _ = ∑ S' ∈ S.powerset, ∑ x : BitString n,
                ((2 : ℝ) ^ S.card)⁻¹ *
                  (chi ℝ S' yExt * ((D x).toReal * (chi ℝ T x * chi ℝ S' x))) :=
              Finset.sum_comm
          _ = ((2 : ℝ) ^ S.card)⁻¹ *
                ∑ S' ∈ S.powerset, chi ℝ S' yExt *
                  (∑ x : BitString n, (D x).toReal * (chi ℝ T x * chi ℝ S' x)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun S' _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
          _ = ((2 : ℝ) ^ S.card)⁻¹ * ∑ S' ∈ S.powerset, chi ℝ S' yExt * bias D (T ∪ S') := by
              refine congrArg _ (Finset.sum_congr rfl fun S' hS' => congrArg _ ?_)
              have hdisj' : Disjoint T S' := Disjoint.mono_right (Finset.mem_powerset.mp hS') hdisj
              refine Finset.sum_congr rfl fun x _ => congrArg _ ?_
              rw [chi_eq_prod_signVal, chi_eq_prod_signVal, chi_eq_prod_signVal,
                Finset.prod_union hdisj']
      rw [hnum_eq, abs_mul, abs_of_nonneg (by positivity)]
      calc ((2 : ℝ) ^ S.card)⁻¹ * |∑ S' ∈ S.powerset, chi ℝ S' yExt * bias D (T ∪ S')|
          ≤ ((2 : ℝ) ^ S.card)⁻¹ * ∑ S' ∈ S.powerset, |chi ℝ S' yExt * bias D (T ∪ S')| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ ((2 : ℝ) ^ S.card)⁻¹ * ∑ _S' ∈ S.powerset, ε := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S' _ => ?_) (by positivity)
            rw [abs_mul, abs_chi, one_mul]
            exact hD (T ∪ S') (hT.mono Finset.subset_union_left)
        _ = ε := by
            rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            field_simp
    have hmul : 1 ≤ (2 : ℝ) ^ (S.card + 1) * probY := by
      have := mul_le_mul_of_nonneg_left hprob_lb (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (S.card + 1))
      rwa [mul_inv_cancel₀ (by positivity)] at this
    calc |∑ x with S.restrict x = y, (D x).toReal * chi ℝ T x|
        ≤ ε := hnum_ub
      _ = ε * 1 := (mul_one ε).symm
      _ ≤ ε * ((2 : ℝ) ^ (S.card + 1) * probY) := mul_le_mul_of_nonneg_left hmul hε
      _ = (2 : ℝ) ^ (S.card + 1) * ε * probY := by ring

end Papers.arxiv_2506_01832
