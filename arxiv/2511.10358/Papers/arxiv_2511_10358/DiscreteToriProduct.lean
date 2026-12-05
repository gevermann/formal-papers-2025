module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Wan, Heng Zhang, "Observable sets
   for Schrödinger equations on combinatorial graphs", arXiv:2511.10358,
   https://arxiv.org/abs/2511.10358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.DiscreteTorus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2511_10358.Defs
public import Papers.arxiv_2511_10358.FiniteGraphs
public import Papers.arxiv_2511_10358.LatticesAndDensity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card

/-!
# Discrete Torus Eigenfunctions, Zero Counts, and Product Constructions (`arXiv:2511.10358`, §3.2)

This module formalizes the Fourier eigenbasis, zero-set homomorphism counting, and unobservable
product eigenfunctions from Section 3.2 of Zhiqiang Wan and Heng Zhang,
*Observable sets for Schrödinger equations on combinatorial graphs* (`arXiv:2511.10358`):

* `torusEigval`, `torusEigenfuncLp`, `graphLaplacianCLM_torusEigenfuncLp`,
  `torus_fourier_expansion`, `torus_fourier_coeff_eigval`, `piAddChar_ne_zero`: discrete torus
  characters `ZMod.piAddChar N k`, their Laplacian eigenvalues `μ(k)`, and eigenspace Fourier
  decomposition.
* `torusSin`, `dotHom`, `S_sin`, `zeroSet_torusSin`, `ncard_zmod_dvd`: `prop:zero-count`
  (`WZlatex.tex:1947-2001`), counting the zero set of `sin(2π ⟨k, x⟩ / N)` via `dotHom`.
* `productEigenfunc`, `productEigenfuncLp`, `E_prod`, `E_prod_def`, `oddPrimeMin`,
  `zmod_div_angle_eq`, `zmod_sin_quarter_zero_iff_even`, `sin_zmod_mul_eq_sin_nat`,
  `ncard_E_prod_const`, `productConstruct_unobservable_and_card`: `thm:product-size`
  constructing product eigenfunctions vanishing on `E_prod` and computing `|E_prod|` for both
  `4 ∣ N` and `4 ∤ N`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Real

namespace Papers.arxiv_2511_10358

/-! ### 1. Torus characters, Laplacian eigenvalues, and Fourier decomposition -/

section TorusEigenbasis

/-- Laplacian eigenvalue `μ(k) = 2 ∑ j, cos(2π k_j / N) - 2d` of the torus character `φ_k`. -/
@[expose]
def torusEigval (N d : ℕ) (k : Fin d → ZMod N) : ℝ :=
  2 * ∑ j : Fin d, Real.cos (2 * Real.pi * ((k j).val : ℝ) / N) - 2 * d

theorem torusEigval_def (N d : ℕ) (k : Fin d → ZMod N) :
    torusEigval N d k =
      2 * ∑ j : Fin d, Real.cos (2 * Real.pi * ((k j).val : ℝ) / N) - 2 * d := rfl

private lemma stdAddChar_eq_exp_val {N : ℕ} [NeZero N] (a : ZMod N) :
    ZMod.stdAddChar a =
      Complex.exp (((2 * Real.pi * (a.val : ℝ) / N : ℝ) : ℂ) * Complex.I) := by
  have ha : a = ((a.val : ℤ) : ZMod N) := by simp
  conv_lhs => rw [ha, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

private lemma stdAddChar_neg_eq_exp_val {N : ℕ} [NeZero N] (a : ZMod N) :
    ZMod.stdAddChar (-a) =
      Complex.exp (-((2 * Real.pi * (a.val : ℝ) / N : ℝ) : ℂ) * Complex.I) := by
  have ha : -a = ((-(a.val : ℤ) : ℤ) : ZMod N) := by simp
  conv_lhs => rw [ha, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

private lemma stdAddChar_re_eq_cos {N : ℕ} [NeZero N] (a : ZMod N) :
    (ZMod.stdAddChar a).re = Real.cos (2 * Real.pi * (a.val : ℝ) / N) := by
  rw [stdAddChar_eq_exp_val, Complex.exp_ofReal_mul_I_re]

private lemma cos_zmod_neg {N : ℕ} [NeZero N] (a : ZMod N) :
    Real.cos (2 * Real.pi * ((-a).val : ℝ) / N) =
      Real.cos (2 * Real.pi * (a.val : ℝ) / N) := by
  rw [← stdAddChar_re_eq_cos (-a), ← stdAddChar_re_eq_cos a]
  have hconj : ZMod.stdAddChar (-a) = starRingEnd ℂ (ZMod.stdAddChar a) := by
    rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
  rw [hconj, Complex.conj_re]

theorem torusEigval_neg {N d : ℕ} [NeZero N] (k : Fin d → ZMod N) :
    torusEigval N d (-k) = torusEigval N d k := by
  simp only [torusEigval, Pi.neg_apply]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ cos_zmod_neg (k j)

/-- Discrete torus character `φ_k(x) = exp(2π i ⟨k, x⟩ / N)` as an element of `ℓ²(T_N^d)`. -/
@[expose]
def torusEigenfuncLp (N d : ℕ) [NeZero N] (k : Fin d → ZMod N) :
    lp (fun _ : Fin d → ZMod N ↦ ℂ) 2 :=
  ⟨fun x ↦ ZMod.piAddChar N k x, Memℓp.all _⟩

@[simp]
theorem torusEigenfuncLp_apply {N d : ℕ} [NeZero N] (k x : Fin d → ZMod N) :
    torusEigenfuncLp N d k x = ZMod.piAddChar N k x := rfl

theorem torusEigenfuncLp_ne_zero {N d : ℕ} [NeZero N] (k : Fin d → ZMod N) :
    torusEigenfuncLp N d k ≠ 0 := fun h ↦ by
  have h0 : torusEigenfuncLp N d k 0 = 0 := by rw [h]; rfl
  simp only [torusEigenfuncLp_apply, ZMod.piAddChar_zero_right] at h0
  exact one_ne_zero h0

theorem piAddChar_ne_zero {N d : ℕ} [NeZero N] (k x : Fin d → ZMod N) :
    ZMod.piAddChar N k x ≠ 0 := fun h0 ↦ by
  have hn := ZMod.norm_piAddChar N k x
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

private lemma stdAddChar_add_neg_eq_two_cos {N : ℕ} [NeZero N] (a : ZMod N) :
    ZMod.stdAddChar a + ZMod.stdAddChar (-a) =
      ((2 * Real.cos (2 * Real.pi * (a.val : ℝ) / N) : ℝ) : ℂ) := by
  have hna : ZMod.stdAddChar (-a) = starRingEnd ℂ (ZMod.stdAddChar a) := by
    rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
  rw [hna, Complex.add_conj, stdAddChar_re_eq_cos]

theorem graphLaplacianFun_piAddChar {N d : ℕ} [NeZero N] (hN : 3 ≤ N) (k x : Fin d → ZMod N) :
    graphLaplacianFun (torusGraph N d) (fun y ↦ ZMod.piAddChar N k y) x =
      (torusEigval N d k : ℂ) * ZMod.piAddChar N k x := by
  rw [graphLaplacianFun_torusGraph hN]
  have hterm : ∀ j : Fin d,
      ZMod.piAddChar N k (x + Pi.single j (1 : ZMod N)) +
          ZMod.piAddChar N k (x - Pi.single j (1 : ZMod N)) =
        ((2 * Real.cos (2 * Real.pi * ((k j).val : ℝ) / N) : ℝ) : ℂ) *
          ZMod.piAddChar N k x := fun j ↦ by
    rw [ZMod.piAddChar_apply, ZMod.piAddChar_apply, ZMod.piAddChar_apply, dotProduct_add,
      dotProduct_sub, dotProduct_single, mul_one, AddChar.map_add_eq_mul, sub_eq_add_neg,
      AddChar.map_add_eq_mul, ← mul_add, stdAddChar_add_neg_eq_two_cos]
    ring
  simp_rw [hterm, ← Finset.sum_mul]
  rw [torusEigval_def]; push_cast; simp only [Finset.mul_sum]; ring

theorem graphLaplacianCLM_torusEigenfuncLp {N d : ℕ} [NeZero N] (hN : 3 ≤ N)
    (k : Fin d → ZMod N) :
    graphLaplacianCLM (torusGraph N d) (boundedDegree_torusGraph N d) (torusEigenfuncLp N d k) =
      (torusEigval N d k : ℂ) • torusEigenfuncLp N d k := by
  ext x
  rw [graphLaplacianCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  exact graphLaplacianFun_piAddChar hN k x

private lemma graphLaplacianFun_finset_sum {N d : ℕ} [NeZero N] {ι : Type*}
    (S : Finset ι) (g : ι → (Fin d → ZMod N) → ℂ) (x : Fin d → ZMod N) :
    graphLaplacianFun (torusGraph N d) (∑ i ∈ S, g i) x =
      ∑ i ∈ S, graphLaplacianFun (torusGraph N d) (g i) x := by
  induction S using Finset.cons_induction with
  | empty => simp [graphLaplacianFun_apply]
  | cons a S' _ ih => rw [Finset.sum_cons, Finset.sum_cons, graphLaplacianFun_add, ih]

/-- Fourier expansion of any function `f : (Fin d → ZMod N) → ℂ` in characters `φ_k`. -/
theorem torus_fourier_expansion {N d : ℕ} [NeZero N] (f : (Fin d → ZMod N) → ℂ)
    (x : Fin d → ZMod N) :
    f x = ∑ k : Fin d → ZMod N,
      (((N : ℂ) ^ d)⁻¹ * ZMod.piDFT f k) * ZMod.piAddChar N k x := by
  have hinv := congr_fun (ZMod.piIDFT_piDFT f) x
  rw [ZMod.piIDFT_apply_sum, Fintype.card_fin] at hinv
  nth_rw 1 [← hinv]; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [ZMod.piAddChar_symm]; ring

private lemma piDFT_sum_piAddChar {N d : ℕ} [NeZero N] (a : (Fin d → ZMod N) → ℂ)
    (k₀ : Fin d → ZMod N) :
    ZMod.piDFT (fun x ↦ ∑ k : Fin d → ZMod N, a k * ZMod.piAddChar N k x) k₀ =
      (N : ℂ) ^ d * a k₀ := by
  have hfun : (fun x ↦ ∑ k : Fin d → ZMod N, a k * ZMod.piAddChar N k x) =
      ZMod.piIDFT (fun k ↦ (N : ℂ) ^ d * a k) := by
    ext x
    rw [ZMod.piIDFT_apply_sum, Fintype.card_fin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hN0 : (N : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne N))
    rw [ZMod.piAddChar_symm, ← mul_assoc, inv_mul_cancel_left₀ hN0]
  rw [hfun, ZMod.piDFT_piIDFT]

/-- Any nonzero Fourier coefficient of a `Δ_disc`-eigenfunction has eigenvalue `lam`. -/
theorem torus_fourier_coeff_eigval {N d : ℕ} [NeZero N] (hN : 3 ≤ N)
    {lam : ℝ} {f : (Fin d → ZMod N) → ℂ}
    (hf : ∀ x : Fin d → ZMod N, graphLaplacianFun (torusGraph N d) f x = (lam : ℂ) * f x)
    (k : Fin d → ZMod N) (hk : ((N : ℂ) ^ d)⁻¹ * ZMod.piDFT f k ≠ 0) :
    torusEigval N d k = lam := by
  let c : (Fin d → ZMod N) → ℂ := fun m ↦ ((N : ℂ) ^ d)⁻¹ * ZMod.piDFT f m
  have hf_eq : f = ∑ m : Fin d → ZMod N, fun y ↦ c m * ZMod.piAddChar N m y := by
    ext y; simpa [c] using torus_fourier_expansion f y
  have heq_fun : (fun x ↦ ∑ m : Fin d → ZMod N, (c m * (torusEigval N d m : ℂ)) *
        ZMod.piAddChar N m x) =
      (fun x ↦ ∑ m : Fin d → ZMod N, (c m * (lam : ℂ)) * ZMod.piAddChar N m x) := by
    ext x
    have hL : graphLaplacianFun (torusGraph N d) f x =
        ∑ m : Fin d → ZMod N, (c m * (torusEigval N d m : ℂ)) * ZMod.piAddChar N m x := by
      rw [hf_eq, graphLaplacianFun_finset_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      change graphLaplacianFun (torusGraph N d) (c m • fun y ↦ ZMod.piAddChar N m y) x = _
      rw [graphLaplacianFun_smul, graphLaplacianFun_piAddChar hN]; ring
    have hR : (lam : ℂ) * f x =
        ∑ m : Fin d → ZMod N, (c m * (lam : ℂ)) * ZMod.piAddChar N m x := by
      nth_rw 1 [torus_fourier_expansion f x]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by dsimp [c]; ring
    rw [← hL, ← hR, hf x]
  have hdft := congrArg (fun g ↦ ZMod.piDFT g k) heq_fun
  rw [piDFT_sum_piAddChar, piDFT_sum_piAddChar] at hdft
  have hN0 : (N : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hcm' : c k * ((torusEigval N d k : ℂ) - (lam : ℂ)) = 0 := by
    linear_combination mul_left_cancel₀ hN0 hdft
  exact Complex.ofReal_inj.mp (sub_eq_zero.mp ((mul_eq_zero.mp hcm').resolve_left hk))

end TorusEigenbasis

/-! ### 2. Zero set size via group homomorphisms (`prop:zero-count`) -/

section ZeroCount

/-- Real-valued sine eigenfunction `ψ_k^{\sin}(x) = sin(2π ⟨k, x⟩ / N)` on `T_N^d`. -/
@[expose]
def torusSin (N d : ℕ) (k x : Fin d → ZMod N) : ℂ :=
  Real.sin (2 * Real.pi * ((k ⬝ᵥ x).val : ℝ) / N)

theorem torusSin_def (N d : ℕ) (k : Fin d → ZMod N) :
    torusSin N d k = fun x ↦ (Real.sin (2 * Real.pi * ((k ⬝ᵥ x).val : ℝ) / N) : ℂ) := rfl

@[simp]
theorem torusSin_apply (N d : ℕ) (k x : Fin d → ZMod N) :
    torusSin N d k x = Real.sin (2 * Real.pi * ((k ⬝ᵥ x).val : ℝ) / N) := rfl

/-- Coordinate dot-product homomorphism `F_k : (ℤ/Nℤ)^d →+ ℤ/Nℤ`. -/
@[expose]
def dotHom (N d : ℕ) (k : Fin d → ZMod N) : (Fin d → ZMod N) →+ ZMod N where
  toFun x := k ⬝ᵥ x
  map_zero' := dotProduct_zero k
  map_add' := dotProduct_add k

@[simp]
theorem dotHom_apply (N d : ℕ) (k x : Fin d → ZMod N) : dotHom N d k x = k ⬝ᵥ x := rfl

/-- Residues `r ∈ ℤ/Nℤ` where `sin(2π r / N) = 0`. -/
@[expose]
def S_sin (N : ℕ) : Set (ZMod N) :=
  {r : ZMod N | Real.sin (2 * Real.pi * (r.val : ℝ) / N) = 0}

theorem mem_S_sin_iff {N : ℕ} [NeZero N] {r : ZMod N} :
    r ∈ S_sin N ↔ r = 0 ∨ (2 ∣ N ∧ r = ((N / 2 : ℕ) : ZMod N)) := by
  rw [S_sin, Set.mem_ofPred_eq, Real.sin_eq_zero_iff]
  have hNpos : 0 < N := NeZero.pos N
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hrlt : r.val < N := ZMod.val_lt r
  constructor
  · rintro ⟨m, hm⟩
    have hmR : (m : ℝ) * (N : ℝ) = 2 * (r.val : ℝ) := by
      have h1 := congrArg (· * (N : ℝ) / Real.pi) hm
      field_simp [hpi, hNr] at h1; linarith
    have hmZ : m * (N : ℤ) = 2 * (r.val : ℤ) := by exact_mod_cast hmR
    have hm_nonneg : 0 ≤ m := by
      by_contra hm0
      have hneg : m * (N : ℤ) < 0 := mul_neg_of_neg_of_pos (not_le.mp hm0) (by omega)
      omega
    have hm_lt : m < 2 := by
      by_contra hm2
      have hge : 2 * (N : ℤ) ≤ m * (N : ℤ) := by nlinarith
      omega
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · exact Or.inl (ZMod.val_injective N (by simp [show r.val = 0 by omega]))
    · refine Or.inr ⟨⟨r.val, by omega⟩, ZMod.val_injective N ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
  · rintro (rfl | ⟨⟨q, hq⟩, rfl⟩)
    · exact ⟨0, by simp⟩
    · refine ⟨1, ?_⟩
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [ZMod.val_natCast, hq, Nat.mul_div_cancel_left _ (by norm_num),
        Nat.mod_eq_of_lt (by omega)]
      push_cast; field_simp [hq0]

theorem S_sin_eq {N : ℕ} [NeZero N] :
    S_sin N = if 2 ∣ N then {0, ((N / 2 : ℕ) : ZMod N)} else {0} := by
  ext r; rw [mem_S_sin_iff]; split_ifs with h2 <;> simp [h2]

private lemma finset_gcd_eq_sum_int {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∃ c : ι → ℤ, ((s.gcd f : ℕ) : ℤ) = ∑ i ∈ s, (f i : ℤ) * c i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨c', hc'⟩ := ih
      let x := Nat.gcdA (f a) (s.gcd f)
      let y := Nat.gcdB (f a) (s.gcd f)
      refine ⟨fun i ↦ if i = a then x else y * c' i, ?_⟩
      have hgcd_ins : (insert a s).gcd f = Nat.gcd (f a) (s.gcd f) := Finset.gcd_insert
      rw [hgcd_ins, Nat.gcd_eq_gcd_ab, Finset.sum_insert ha, hc']
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hsum : ∑ i ∈ s, (f i : ℤ) * (if i = a then x else y * c' i) =
          y * ∑ i ∈ s, (f i : ℤ) * c' i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hia]; ring
      rw [hsum, ← hc']; dsimp only [x, y]; ring

private lemma range_dotHom_eq {N d : ℕ} [NeZero N] (k : Fin d → ZMod N) :
    Set.range (dotHom N d k) =
      {r : ZMod N | Nat.gcd N ((Finset.univ : Finset (Fin d)).gcd fun j ↦ (k j).val) ∣ r.val} := by
  let g : ℕ := (Finset.univ : Finset (Fin d)).gcd fun j ↦ (k j).val
  let d₀ : ℕ := Nat.gcd N g
  ext r; rw [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩
    have hdot : dotHom N d k x = (((∑ j : Fin d, (k j).val * (x j).val : ℕ) : ℕ) : ZMod N) := by
      simp only [dotHom_apply, dotProduct, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [hdot, ZMod.val_natCast, Nat.dvd_mod_iff (Nat.gcd_dvd_left N g)]
    exact Finset.dvd_sum fun j _ ↦
      dvd_mul_of_dvd_left ((Nat.gcd_dvd_right N g).trans (Finset.gcd_dvd (Finset.mem_univ j))) _
  · rintro ⟨q, hq⟩
    obtain ⟨c, hc⟩ := finset_gcd_eq_sum_int (Finset.univ : Finset (Fin d)) (fun j ↦ (k j).val)
    have hd0 : (d₀ : ℤ) = (N : ℤ) * Nat.gcdA N g + (g : ℤ) * Nat.gcdB N g :=
      Nat.gcd_eq_gcd_ab N g
    let x : Fin d → ZMod N := fun j ↦ ((q : ℤ) * Nat.gcdB N g * c j : ℤ)
    refine ⟨x, ?_⟩
    have hk : ∀ j : Fin d, k j = (((k j).val : ℤ) : ZMod N) := fun j ↦ by simp
    have hcalc : dotHom N d k x =
        (((q : ℤ) * Nat.gcdB N g * ∑ j : Fin d, ((k j).val : ℤ) * c j : ℤ) : ZMod N) := by
      simp only [dotHom_apply, dotProduct, x]
      conv_lhs => arg 2; ext j; rw [hk j]
      push_cast; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hz : (q : ℤ) * Nat.gcdB N g * (g : ℤ) =
        (q : ℤ) * (d₀ : ℤ) - (q : ℤ) * Nat.gcdA N g * (N : ℤ) := by
      linear_combination -(q : ℤ) * hd0
    have hqN : (((q : ℤ) * Nat.gcdB N g * (g : ℤ) : ℤ) : ZMod N) = ((r.val : ℕ) : ZMod N) := by
      rw [hz]; push_cast; simp only [ZMod.natCast_self, mul_zero, sub_zero]
      norm_cast; rw [hq, mul_comm]
    rw [hcalc, ← hc, show ((Finset.univ : Finset (Fin d)).gcd fun j ↦ (k j).val) = g from rfl,
      hqN, ZMod.natCast_zmod_val]

theorem ncard_zmod_dvd {N m : ℕ} [NeZero N] (hm : 0 < m) (hmN : m ∣ N) :
    {r : ZMod N | m ∣ r.val}.ncard = N / m := by
  let f : Fin (N / m) → ZMod N := fun j ↦ ((m * j.val : ℕ) : ZMod N)
  have hf_val : ∀ j : Fin (N / m), (f j).val = m * j.val := fun j ↦ by
    have hlt : m * j.val < N :=
      (Nat.mul_lt_mul_of_pos_left j.isLt hm).trans_le (Nat.mul_div_cancel' hmN).le
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
    have hv := congrArg ZMod.val h
    rw [hf_val, hf_val] at hv
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm hv)
  have hrange : Set.range f = {r : ZMod N | m ∣ r.val} := by
    ext r; simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ hf_val j ▸ dvd_mul_right m j.val, fun ⟨q, hq⟩ ↦ ?_⟩
    have hqlt : q < N / m :=
      Nat.lt_of_mul_lt_mul_left (by rw [← hq, Nat.mul_div_cancel' hmN]; exact ZMod.val_lt r)
    exact ⟨⟨q, hqlt⟩, ZMod.val_injective N (by rw [hf_val, hq])⟩
  rw [← hrange, Set.ncard_range_of_injective hf_inj, Nat.card_fin]

private lemma ncard_preimage_addMonoidHom {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Finite A] [Finite B] (F : A →+ B) (S : Set B) :
    (F ⁻¹' S).ncard = (S ∩ Set.range F).ncard * {y : A | F y = 0}.ncard := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  have hpre : (F ⁻¹' S) =
      (((S ∩ Set.range F).toFinset).biUnion fun r ↦ Finset.univ.filter fun x : A ↦ F x = r) := by
    ext x
    simp only [Set.mem_preimage, Finset.coe_biUnion, Set.mem_toFinset, Set.mem_inter_iff,
      Set.mem_range, Set.mem_iUnion, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, exists_prop]
    exact ⟨fun hx ↦ ⟨F x, ⟨hx, x, rfl⟩, rfl⟩, fun ⟨_, ⟨hS, _⟩, hr⟩ ↦ hr ▸ hS⟩
  rw [hpre, Set.ncard_coe_finset, Finset.card_biUnion]
  · have hfib : ∀ r ∈ (S ∩ Set.range F).toFinset,
        (Finset.univ.filter fun x : A ↦ F x = r).card = {y : A | F y = 0}.ncard := by
      intro r hr
      rw [Set.mem_toFinset] at hr
      obtain ⟨x₀, hx₀⟩ := hr.2
      have hker : {y : A | F y = 0}.ncard = (Finset.univ.filter fun y : A ↦ F y = 0).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext y; simp
      rw [hker]
      refine Finset.card_bij (fun x _ ↦ x - x₀) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ sub_left_inj.mp h)
        (fun y hy ↦ ?_)
      · rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, by rw [map_sub, hx.2, hx₀, sub_self]⟩
      · rw [Finset.mem_filter] at hy
        exact ⟨y + x₀, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [map_add, hy.2, hx₀, zero_add]⟩, add_sub_cancel_right y x₀⟩
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset,
      Set.coe_toFinset]
  · intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rw [Finset.mem_filter] at hx₁ hx₂
    exact hne (hx₁.2.symm.trans hx₂.2)

/-- Zero-set preimage identity and exact cardinality formula for `torusSin N d k` via the fiber
size of `dotHom N d k`. -/
theorem zeroSet_torusSin {N d : ℕ} [NeZero N] (hd : 1 ≤ d) (k : Fin d → ZMod N) :
    {x | torusSin N d k x = 0} = dotHom N d k ⁻¹' (S_sin N ∩ Set.range (dotHom N d k)) ∧
      {x | torusSin N d k x = 0}.ncard =
        (S_sin N ∩ Set.range (dotHom N d k)).ncard *
          Nat.gcd N ((Finset.univ : Finset (Fin d)).gcd fun j ↦ (k j).val) * N ^ (d - 1) := by
  let d₀ := Nat.gcd N ((Finset.univ : Finset (Fin d)).gcd fun j ↦ (k j).val)
  have hpre : {x | torusSin N d k x = 0} =
      dotHom N d k ⁻¹' (S_sin N ∩ Set.range (dotHom N d k)) := by
    ext x
    simp only [Set.mem_ofPred_eq, torusSin_apply, Complex.ofReal_eq_zero, Set.mem_preimage,
      Set.mem_inter_iff, S_sin, dotHom_apply, Set.mem_range]
    exact ⟨fun h ↦ ⟨h, x, rfl⟩, fun h ↦ h.1⟩
  have hS : {x | torusSin N d k x = 0} = dotHom N d k ⁻¹' S_sin N := by
    ext x
    simp only [Set.mem_ofPred_eq, torusSin_apply, Complex.ofReal_eq_zero, Set.mem_preimage,
      S_sin, dotHom_apply]
  have hd₀_dvd : d₀ ∣ N := Nat.gcd_dvd_left N _
  have hd₀_pos : 0 < d₀ := Nat.pos_of_dvd_of_pos hd₀_dvd (NeZero.pos N)
  have hrange_card : (Set.range (dotHom N d k)).ncard = N / d₀ := by
    rw [range_dotHom_eq]; exact ncard_zmod_dvd hd₀_pos hd₀_dvd
  have htot : N ^ d = (N / d₀) * {y : Fin d → ZMod N | dotHom N d k y = 0}.ncard := by
    have huniv := ncard_preimage_addMonoidHom (dotHom N d k) Set.univ
    rwa [Set.preimage_univ, Set.ncard_univ, Nat.card_fun, Nat.card_zmod, Nat.card_fin,
      Set.univ_inter, hrange_card] at huniv
  have hpow : N ^ d = (N / d₀) * (d₀ * N ^ (d - 1)) := by
    have hsplit : N ^ d = N * N ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_add, pow_one, mul_comm]
    rw [hsplit]; nth_rw 1 [← Nat.div_mul_cancel hd₀_dvd]; ring
  have hker : {y : Fin d → ZMod N | dotHom N d k y = 0}.ncard = d₀ * N ^ (d - 1) :=
    mul_left_cancel₀ (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hd₀_dvd) hd₀_pos).ne'
      (htot.symm.trans hpow)
  refine ⟨hpre, ?_⟩
  rw [hS, ncard_preimage_addMonoidHom, hker, mul_assoc]

end ZeroCount

/-! ### 3. Product eigenfunctions and `thm:product-size` -/

section ProductConstruction

/-- Product eigenfunction `Ψ_r(x) = ∏ j, sin(2π r_j x_j / N)` on `T_N^d`. -/
@[expose]
def productEigenfunc (N d : ℕ) (r x : Fin d → ZMod N) : ℂ :=
  ∏ j : Fin d, (Real.sin (2 * Real.pi * ((r j * x j).val : ℝ) / N) : ℂ)

theorem productEigenfunc_def (N d : ℕ) (r : Fin d → ZMod N) :
    productEigenfunc N d r =
      fun x ↦ ∏ j : Fin d, (Real.sin (2 * Real.pi * ((r j * x j).val : ℝ) / N) : ℂ) := rfl

@[simp]
theorem productEigenfunc_apply (N d : ℕ) (r x : Fin d → ZMod N) :
    productEigenfunc N d r x =
      ∏ j : Fin d, (Real.sin (2 * Real.pi * ((r j * x j).val : ℝ) / N) : ℂ) := rfl

/-- `Ψ_r` viewed in `ℓ²(T_N^d)`. -/
@[expose]
def productEigenfuncLp (N d : ℕ) [NeZero N] (r : Fin d → ZMod N) :
    lp (fun _ : Fin d → ZMod N ↦ ℂ) 2 :=
  ⟨productEigenfunc N d r, Memℓp.all _⟩

@[simp]
theorem productEigenfuncLp_apply {N d : ℕ} [NeZero N] (r x : Fin d → ZMod N) :
    productEigenfuncLp N d r x = productEigenfunc N d r x := rfl

theorem sin_zmod_mul_eq_sin_nat {N : ℕ} [NeZero N] (a b : ZMod N) :
    Real.sin (2 * Real.pi * ((a * b).val : ℝ) / N) =
      Real.sin (2 * Real.pi * ((a.val * b.val : ℕ) : ℝ) / N) := by
  have hmod : a.val * b.val = (a * b).val + N * (a.val * b.val / N) := by
    rw [ZMod.val_mul]; exact (Nat.mod_add_div (a.val * b.val) N).symm
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have harg : 2 * Real.pi * ((a.val * b.val : ℕ) : ℝ) / N =
      2 * Real.pi * ((a * b).val : ℝ) / N + ((a.val * b.val / N : ℕ) : ℝ) * (2 * Real.pi) := by
    have hmodR : ((a.val * b.val : ℕ) : ℝ) =
        ((a * b).val : ℝ) + (N : ℝ) * ((a.val * b.val / N : ℕ) : ℝ) := by
      exact_mod_cast hmod
    rw [hmodR]; field_simp [hN0]
  rw [harg, Real.sin_add_nat_mul_two_pi]

private lemma sin_zmod_eq_exp_sub {N : ℕ} [NeZero N] (a b : ZMod N) :
    (Real.sin (2 * Real.pi * ((a * b).val : ℝ) / N) : ℂ) =
      ∑ c : Bool, (if c then -(Complex.I / 2) else Complex.I / 2) *
        ZMod.stdAddChar ((if c then a else -a) * b) := by
  rw [Fintype.sum_bool]
  have hpos := stdAddChar_eq_exp_val (a * b)
  have hneg : ZMod.stdAddChar (-a * b) =
      Complex.exp (-((2 * Real.pi * ((a * b).val : ℝ) / N : ℝ) : ℂ) * Complex.I) := by
    rw [show -a * b = -(a * b) by ring]; exact stdAddChar_neg_eq_exp_val (a * b)
  simp only [ite_true, ite_false, Bool.false_eq_true, hpos, hneg]
  have hsin : ∀ z : ℂ, Complex.sin z =
      (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2 := fun _ ↦ rfl
  rw [Complex.ofReal_sin, hsin]; ring

private lemma addChar_map_sum_eq_prod {A R ι : Type*} [AddCommMonoid A] [CommMonoidWithZero R]
    (ψ : AddChar A R) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, ψ.map_add_eq_mul, ih]

theorem productEigenfunc_eq_sum_piAddChar {N d : ℕ} [NeZero N] (r x : Fin d → ZMod N) :
    productEigenfunc N d r x =
      ∑ s : Fin d → Bool,
        (∏ j : Fin d, if s j then -(Complex.I / 2) else Complex.I / 2) *
          ZMod.piAddChar N (fun j ↦ if s j then r j else -r j) x := by
  rw [productEigenfunc_apply]
  have hfactor : (∏ j : Fin d, (Real.sin (2 * Real.pi * ((r j * x j).val : ℝ) / N) : ℂ)) =
      ∏ j : Fin d, ∑ b : Bool, (if b then -(Complex.I / 2) else Complex.I / 2) *
        ZMod.stdAddChar ((if b then r j else -r j) * x j) :=
    Finset.prod_congr rfl fun j _ ↦ sin_zmod_eq_exp_sub (r j) (x j)
  rw [hfactor, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.prod_mul_distrib, ZMod.piAddChar_apply, dotProduct, addChar_map_sum_eq_prod]

theorem graphLaplacianCLM_productEigenfuncLp {N d : ℕ} [NeZero N] (hN : 3 ≤ N)
    (r : Fin d → ZMod N) :
    graphLaplacianCLM (torusGraph N d) (boundedDegree_torusGraph N d)
        (productEigenfuncLp N d r) =
      (torusEigval N d r : ℂ) • productEigenfuncLp N d r := by
  ext x
  rw [graphLaplacianCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    productEigenfuncLp_apply]
  have hfun : (productEigenfuncLp N d r : (Fin d → ZMod N) → ℂ) =
      ∑ s : Fin d → Bool,
        fun y ↦ (∏ j : Fin d, if s j then -(Complex.I / 2) else Complex.I / 2) *
          ZMod.piAddChar N (fun j ↦ if s j then r j else -r j) y := by
    ext y; rw [Finset.sum_apply, productEigenfuncLp_apply, productEigenfunc_eq_sum_piAddChar]
  rw [hfun, graphLaplacianFun_finset_sum]
  have heig_s : ∀ s : Fin d → Bool,
      torusEigval N d (fun j ↦ if s j then r j else -r j) = torusEigval N d r := fun s ↦ by
    simp only [torusEigval]; congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases s j
    · exact cos_zmod_neg (r j)
    · rfl
  have hterm : ∀ s : Fin d → Bool,
      graphLaplacianFun (torusGraph N d)
          (fun y ↦ (∏ j : Fin d, if s j then -(Complex.I / 2) else Complex.I / 2) *
            ZMod.piAddChar N (fun j ↦ if s j then r j else -r j) y) x =
        (torusEigval N d r : ℂ) *
          ((∏ j : Fin d, if s j then -(Complex.I / 2) else Complex.I / 2) *
            ZMod.piAddChar N (fun j ↦ if s j then r j else -r j) x) := fun s ↦ by
    change graphLaplacianFun (torusGraph N d)
        ((∏ j : Fin d, if s j then -(Complex.I / 2) else Complex.I / 2) •
          fun y ↦ ZMod.piAddChar N (fun j ↦ if s j then r j else -r j) y) x = _
    rw [graphLaplacianFun_smul, graphLaplacianFun_piAddChar hN, heig_s]; ring
  simp_rw [hterm, ← Finset.mul_sum, ← productEigenfunc_eq_sum_piAddChar]

/-- Zero set union `E_prod(r) = ⋃ j, {x | sin(2π r_j x_j / N) = 0}` of `Ψ_r`. -/
@[expose]
def E_prod (N d : ℕ) (r : Fin d → ZMod N) : Set (Fin d → ZMod N) :=
  ⋃ j : Fin d, {x | Real.sin (2 * Real.pi * (((r j).val * (x j).val : ℕ) : ℝ) / N) = 0}

theorem E_prod_def (N d : ℕ) (r : Fin d → ZMod N) :
    E_prod N d r =
      ⋃ j : Fin d, {x | Real.sin (2 * Real.pi * (((r j).val * (x j).val : ℕ) : ℝ) / N) = 0} :=
  rfl

theorem obsProj_E_prod_productEigenfuncLp {N d : ℕ} [NeZero N] (r : Fin d → ZMod N) :
    obsProj (E_prod N d r) (productEigenfuncLp N d r) = 0 := by
  rw [obsProj_eq_zero_iff]
  rintro x hx
  rw [E_prod, Set.mem_iUnion] at hx
  obtain ⟨j, hj⟩ := hx
  rw [Set.mem_ofPred_eq, ← sin_zmod_mul_eq_sin_nat] at hj
  rw [productEigenfuncLp_apply, productEigenfunc_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, Complex.ofReal_zero])

/-- Smallest odd prime divisor of `N` (defaulting to `3` when none exists). -/
@[expose]
def oddPrimeMin (N : ℕ) : ℕ := by
  classical exact if h : ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ N then Nat.find h else 3

theorem oddPrimeMin_spec {N : ℕ} (hN : 3 ≤ N) (h4 : ¬ 4 ∣ N) :
    Nat.Prime (oddPrimeMin N) ∧ 3 ≤ oddPrimeMin N ∧ oddPrimeMin N ∣ N := by
  have hex : ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ N := by
    by_cases h2 : 2 ∣ N
    · obtain ⟨m, rfl⟩ := h2
      have hm2 : 2 ≤ m := by omega
      have hm_odd : ¬ 2 ∣ m := fun ⟨t, ht⟩ ↦ h4 ⟨t, by omega⟩
      have hm3 : 3 ≤ m := by
        by_contra hlt
        have hm_eq : m = 2 := by omega
        rw [hm_eq] at hm_odd; exact hm_odd (dvd_refl 2)
      let p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      have hp_ne2 : p ≠ 2 := fun h2p ↦ hm_odd (h2p ▸ hp_dvd)
      exact ⟨p, hp, by have := hp.two_le; omega, hp_dvd.trans (dvd_mul_left m 2)⟩
    · let p := N.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ N := Nat.minFac_dvd N
      have hp_ne2 : p ≠ 2 := fun h2p ↦ h2 (h2p ▸ hp_dvd)
      exact ⟨p, hp, by have := hp.two_le; omega, hp_dvd⟩
  classical
  simpa [oddPrimeMin, hex] using Nat.find_spec hex

theorem oddPrimeMin_le {N p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hpN : p ∣ N) :
    oddPrimeMin N ≤ p := by
  have hex : ∃ q : ℕ, Nat.Prime q ∧ 3 ≤ q ∧ q ∣ N := ⟨p, hp, hp3, hpN⟩
  classical
  simpa [oddPrimeMin, hex] using Nat.find_min' hex ⟨hp, hp3, hpN⟩

theorem zmod_div_angle_eq {N m : ℕ} [NeZero N] (hm2 : 2 ≤ m) (hmN : m ∣ N) (k : ℕ) :
    2 * Real.pi * (((((N / m : ℕ) : ZMod N).val * k : ℕ) : ℝ)) / N =
      2 * Real.pi * (k : ℝ) / m := by
  have hNpos : 0 < N := NeZero.pos N
  have hdiv_pos : 0 < N / m := Nat.div_pos (Nat.le_of_dvd hNpos hmN) (by omega)
  have hval : ((N / m : ℕ) : ZMod N).val = N / m := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_self hNpos (by omega))]
  have hmR : ((N / m : ℕ) : ℝ) * (m : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hmN
  have hdiv0 : ((N / m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdiv_pos.ne'
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hval]; push_cast; rw [← hmR]; field_simp [hm0, hdiv0]

private lemma zmod_sin_oddPrime_zero_iff_dvd {N p : ℕ} [NeZero N] (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hpN : p ∣ N) (a : ZMod N) :
    Real.sin (2 * Real.pi * ((((N / p : ℕ) : ZMod N).val * a.val : ℕ) : ℝ) / N) = 0 ↔
      p ∣ a.val := by
  rw [zmod_div_angle_eq (by omega) hpN a.val, Real.sin_eq_zero_iff]
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hiff_int : (∃ n : ℤ, (n : ℝ) * Real.pi = 2 * Real.pi * (a.val : ℝ) / p) ↔
      (p : ℤ) ∣ 2 * (a.val : ℤ) := by
    constructor
    · rintro ⟨n, hn⟩
      have hR : (n : ℝ) * (p : ℝ) = 2 * (a.val : ℝ) := by
        have h1 := congrArg (· * (p : ℝ) / Real.pi) hn
        field_simp [hpi, hp0] at h1; linarith
      exact ⟨n, by exact_mod_cast hR.symm.trans (mul_comm _ _)⟩
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have hR : 2 * (a.val : ℝ) = (p : ℝ) * (n : ℝ) := by exact_mod_cast hn
      field_simp [hp0]; linarith
  rw [hiff_int]
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega : 2 < p)
  have hcop : IsCoprime (p : ℤ) (2 : ℤ) := ((hp.coprime_iff_not_dvd).mpr hp2).isCoprime
  exact ⟨fun hd ↦ Int.natCast_dvd.mp (hcop.dvd_of_dvd_mul_left hd),
    fun hd ↦ dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hd) 2⟩

theorem zmod_sin_quarter_zero_iff_even {N : ℕ} [NeZero N] (h4 : 4 ∣ N) (a : ZMod N) :
    Real.sin (2 * Real.pi * ((((N / 4 : ℕ) : ZMod N).val * a.val : ℕ) : ℝ) / N) = 0 ↔
      2 ∣ a.val := by
  rw [zmod_div_angle_eq (by norm_num) h4 a.val, Real.sin_eq_zero_iff]
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    have h4eq : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [h4eq] at hn
    have hR : 2 * (n : ℝ) = (a.val : ℝ) := by
      have h1 := congrArg (· * 2 / Real.pi) hn
      field_simp [hpi] at h1; linarith
    exact Int.natCast_dvd.mp ⟨n, by exact_mod_cast hR.symm⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn]; push_cast; ring

theorem ncard_E_prod_const {N d : ℕ} [NeZero N] (r₀ : ZMod N) (A : Set (ZMod N))
    (hA : ∀ a : ZMod N, Real.sin (2 * Real.pi * (r₀.val * a.val : ℕ) / N) = 0 ↔ a ∈ A) :
    (E_prod N d (fun _ ↦ r₀)).ncard = N ^ d - (N - A.ncard) ^ d := by
  have hcompl_set : (E_prod N d (fun _ ↦ r₀))ᶜ =
      {x : Fin d → ZMod N | ∀ j : Fin d, x j ∈ Aᶜ} := by
    ext x
    simp only [Set.mem_compl_iff, E_prod, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
    exact forall_congr' fun j ↦ (hA (x j)).not
  have hcompl_card : ((E_prod N d (fun _ ↦ r₀))ᶜ).ncard = (N - A.ncard) ^ d := by
    classical
    have hpi : {x : Fin d → ZMod N | ∀ j : Fin d, x j ∈ Aᶜ} =
        ((Fintype.piFinset fun _ : Fin d ↦ Aᶜ.toFinset : Finset (Fin d → ZMod N)) :
          Set (Fin d → ZMod N)) := by
      ext x; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Fintype.mem_piFinset, Set.mem_toFinset]
    rw [hcompl_set, hpi, Set.ncard_coe_finset, Fintype.card_piFinset]
    have hcard_c : Aᶜ.toFinset.card = N - A.ncard := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset, Set.ncard_compl, Nat.card_zmod]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcard_c]
  have hadd : (E_prod N d (fun _ ↦ r₀)).ncard + ((E_prod N d (fun _ ↦ r₀))ᶜ).ncard = N ^ d := by
    rw [Set.ncard_add_ncard_compl, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  omega

/-- **Product construction and exact cardinality**: for `r₀ = N/4` (when `4 ∣ N`) or
`r₀ = N / oddPrimeMin N` (when `¬ 4 ∣ N`), `E_prod N d r₀` is not observable at any time for the
free Schrödinger equation on `T_N^d` and has cardinality `N^d - (N/2)^d` or
`N^d - (N - N / oddPrimeMin N)^d`. -/
theorem productConstruct_unobservable_and_card {N d : ℕ} [NeZero N] (hN : 3 ≤ N) :
    let r₀ : Fin d → ZMod N :=
      fun _ ↦ if 4 ∣ N then ((N / 4 : ℕ) : ZMod N) else ((N / oddPrimeMin N : ℕ) : ZMod N)
    ¬ ObservableAtAnyTime (torusGraph N d) (boundedDegree_torusGraph N d)
        0 bounded_zero_potential (E_prod N d r₀) ∧
      (E_prod N d r₀).ncard =
        if 4 ∣ N then N ^ d - (N / 2) ^ d else N ^ d - (N - N / oddPrimeMin N) ^ d := by
  intro r₀
  have hne0 : productEigenfuncLp N d r₀ ≠ 0 := by
    intro hzero
    have heval : productEigenfuncLp N d r₀ (fun _ ↦ 1) = 0 := by rw [hzero]; rfl
    rw [productEigenfuncLp_apply, productEigenfunc_apply] at heval
    have hterm : ∀ j : Fin d, Real.sin (2 * Real.pi * ((r₀ j * 1).val : ℝ) / N) ≠ 0 := by
      intro j
      rw [mul_one]
      by_cases h4 : 4 ∣ N
      · have hrj : r₀ j = ((N / 4 : ℕ) : ZMod N) := by simp [r₀, h4]
        have harg : 2 * Real.pi * ((r₀ j).val : ℝ) / N = Real.pi / 2 := by
          rw [hrj]
          have h := zmod_div_angle_eq (N := N) (by norm_num) h4 1
          simp only [Nat.cast_one, mul_one, Nat.cast_ofNat] at h
          linarith
        rw [harg, Real.sin_pi_div_two]; exact one_ne_zero
      · obtain ⟨hp, hp3, hpN⟩ := oddPrimeMin_spec hN h4
        let p := oddPrimeMin N
        have hrj : r₀ j = ((N / p : ℕ) : ZMod N) := by simp [r₀, h4, p]
        have harg : 2 * Real.pi * ((r₀ j).val : ℝ) / N = 2 * Real.pi / p := by
          rw [hrj]
          have h := zmod_div_angle_eq (N := N) (by omega) hpN 1
          simpa using h
        rw [harg]
        have hlt_pi : 2 * Real.pi / (p : ℝ) < Real.pi := by
          rw [div_lt_iff₀ (by positivity)]
          have : (2 : ℝ) < p := by exact_mod_cast (by omega : 2 < p)
          nlinarith [Real.pi_pos]
        exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt_pi).ne'
    exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦ Complex.ofReal_ne_zero.mpr (hterm j)) heval
  refine ⟨not_observableAtAnyTime_of_hidden_eigenfunction (torusGraph N d)
    (boundedDegree_torusGraph N d) hne0 (graphLaplacianCLM_productEigenfuncLp hN r₀)
    (obsProj_E_prod_productEigenfuncLp r₀), ?_⟩
  by_cases h4 : 4 ∣ N
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h4 h]
    have hr0 : r₀ = fun _ ↦ ((N / 4 : ℕ) : ZMod N) := funext fun _ ↦ by simp [r₀, h4]
    rw [hr0, ncard_E_prod_const ((N / 4 : ℕ) : ZMod N) {a : ZMod N | 2 ∣ a.val}
        (fun a ↦ zmod_sin_quarter_zero_iff_even h4 a),
      ncard_zmod_dvd (by norm_num) ((by norm_num : 2 ∣ 4).trans h4),
      show N - N / 2 = N / 2 by omega]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h4]
    obtain ⟨hp, hp3, hpN⟩ := oddPrimeMin_spec hN h4
    let p := oddPrimeMin N
    have hr0 : r₀ = fun _ ↦ ((N / p : ℕ) : ZMod N) := funext fun _ ↦ by simp [r₀, h4, p]
    rw [hr0, ncard_E_prod_const ((N / p : ℕ) : ZMod N) {a : ZMod N | p ∣ a.val}
        (fun a ↦ zmod_sin_oddPrime_zero_iff_dvd hp hp3 hpN a), ncard_zmod_dvd (by omega) hpN]

end ProductConstruction

end Papers.arxiv_2511_10358

end
