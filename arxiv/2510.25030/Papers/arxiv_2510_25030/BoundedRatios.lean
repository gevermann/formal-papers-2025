module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daoji Huang, June Huh, Daniel Soskin,
   Botong Wang, "Bounded ratios for Lorentzian matrices", arXiv:2510.25030,
   https://arxiv.org/abs/2510.25030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25030.LorentzianMatrix

/-! # General Properties of Bounded Ratios and Scaling Action

This module establishes the foundational properties of bounded ratio cones, optimal bounding
constants, uniform Hausdorff approximation, the positive torus scaling action, balancing
conditions, and denominator clearing from Sections 1 and 3 of *Bounded ratios for Lorentzian
matrices* (`arXiv:2510.25030v3`, `BoundedRatios_revision.tex`).

## Main declarations

- `optimalConst_pos`, `optimalConst_le_iff`, `optimalConst_add_le`, `optimalConst_smul`,
  `optimalConst_convex_comb_le`, `log_optimalConst_add_le`, `log_optimalConst_smul`
- `optimalReducedConst_pos`, `optimalReducedConst_le_iff`, `optimalReducedConst_add_le`,
  `optimalReducedConst_smul`, `optimalReducedConst_convex_comb_le`
- `boundedRatios_eq_of_uniform_bound`, `boundedRatios_eq_of_two_sided_bound`,
  `reducedBoundedRatios_eq_of_uniform_bound`, `reducedBoundedRatios_eq_of_two_sided_bound`
- `scaleMatrix`, `ratioMonomial_scaleMatrix`, `balancing_of_mem_boundedRatios`,
  `liftReducedRatio`, `liftReducedRatioLinearMap`, `boundedRatiosEquivReduced`,
  `optimalConst_liftReducedRatio`
- `posPartRatio`, `negPartRatio`, `cleared_inequality_of_mem_boundedRatios`

## Source correspondence

- Section 1 (`arXiv:2510.25030v3`, `BoundedRatios_revision.tex`, lines 219, 377–400): Convexity
  and log-convexity / degree-1 log-homogeneity of `f_X` and `\underline{f}_X`, positive torus
  scaling action, balancing identity `2 α_{ii} = - ∑_{j ≠ i} α_{ij}`, bijection
  `BR(X) ≃ \underline{BR}(X)` with `f_X(α) = \underline{f}_X(π(α))`, and clearing denominators on
  `𝕃_n`.
- Section 3 (`arXiv:2510.25030v3`, `BoundedRatios_revision.tex`,
  lines 1073–1087): `boundedRatios_eq_of_two_sided_bound`, `boundedRatios_eq_of_uniform_bound`,
  `reducedBoundedRatios_eq_of_two_sided_bound`, and `reducedBoundedRatios_eq_of_uniform_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_25030

open Matrix Finset Filter

/-! ### General Properties of Optimal Bounding Constants -/

private noncomputable def upperBoundConst {α : Type*} (S : Set α) (f : α → ℝ) : ℝ :=
  sInf { c : ℝ | 0 < c ∧ ∀ x ∈ S, f x ≤ c }

private lemma upperBoundConst_pos {α : Type*} {S : Set α} (hS : S.Nonempty)
    {f : α → ℝ} (hf_pos : ∀ x ∈ S, 0 < f x)
    (hbdd : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, f x ≤ c) :
    0 < upperBoundConst S f := by
  obtain ⟨x₀, hx₀⟩ := hS
  exact lt_of_lt_of_le (hf_pos x₀ hx₀) (le_csInf hbdd fun _ hc ↦ hc.2 x₀ hx₀)

private lemma le_upperBoundConst {α : Type*} {S : Set α} {f : α → ℝ}
    (hbdd : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, f x ≤ c) {x : α} (hx : x ∈ S) :
    f x ≤ upperBoundConst S f :=
  le_csInf hbdd fun _ hc ↦ hc.2 x hx

private lemma upperBoundConst_le_iff {α : Type*} {S : Set α} {f : α → ℝ}
    (hbdd : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, f x ≤ c) {c : ℝ} (hc : 0 < c) :
    upperBoundConst S f ≤ c ↔ ∀ x ∈ S, f x ≤ c := by
  constructor
  · intro h x hx
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨d, hd, hdc⟩ := exists_lt_of_csInf_lt
      (s := { c : ℝ | 0 < c ∧ ∀ x ∈ S, f x ≤ c })
      hbdd (lt_of_le_of_lt h (lt_add_of_pos_right c hε))
    exact le_trans (hd.2 x hx) (le_of_lt hdc)
  · intro hb
    exact csInf_le ⟨0, fun _ hd ↦ le_of_lt hd.1⟩ ⟨hc, hb⟩

private lemma upperBoundConst_mul_le {α : Type*} {S : Set α} (hS : S.Nonempty)
    {f g fg : α → ℝ} (hf_pos : ∀ x ∈ S, 0 < f x) (hg_pos : ∀ x ∈ S, 0 < g x)
    (hfg : ∀ x ∈ S, fg x = f x * g x)
    (hf_bdd : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, f x ≤ c)
    (hg_bdd : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, g x ≤ c) :
    upperBoundConst S fg ≤ upperBoundConst S f * upperBoundConst S g := by
  have hc₁ : 0 < upperBoundConst S f := upperBoundConst_pos hS hf_pos hf_bdd
  have hc₂ : 0 < upperBoundConst S g := upperBoundConst_pos hS hg_pos hg_bdd
  refine csInf_le ⟨0, fun _ hd ↦ le_of_lt hd.1⟩ ⟨mul_pos hc₁ hc₂, fun x hx ↦ ?_⟩
  rw [hfg x hx]
  exact mul_le_mul (le_upperBoundConst hf_bdd hx) (le_upperBoundConst hg_bdd hx)
    (le_of_lt (hg_pos x hx)) (le_of_lt hc₁)

private lemma upperBoundConst_rpow {α : Type*} {S : Set α} (hS : S.Nonempty)
    {f fr : α → ℝ} (hf_pos : ∀ x ∈ S, 0 < f x) {r : ℝ} (hr : 0 < r)
    (hfr : ∀ x ∈ S, fr x = (f x) ^ r)
    (hf_bdd : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, f x ≤ c) :
    upperBoundConst S fr = (upperBoundConst S f) ^ r := by
  have hc : 0 < upperBoundConst S f := upperBoundConst_pos hS hf_pos hf_bdd
  have hfr_witness :
      0 < (upperBoundConst S f) ^ r ∧ ∀ x ∈ S, fr x ≤ (upperBoundConst S f) ^ r :=
    ⟨Real.rpow_pos_of_pos hc r, fun x hx ↦ by
      rw [hfr x hx]
      exact Real.rpow_le_rpow (le_of_lt (hf_pos x hx)) (le_upperBoundConst hf_bdd hx) (le_of_lt hr)⟩
  have hfr_bdd : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, fr x ≤ c := ⟨_, hfr_witness⟩
  have hle : upperBoundConst S fr ≤ (upperBoundConst S f) ^ r :=
    csInf_le ⟨0, fun _ hd ↦ le_of_lt hd.1⟩ hfr_witness
  have hd : 0 < upperBoundConst S fr := upperBoundConst_pos hS
    (fun x hx ↦ by rw [hfr x hx]; exact Real.rpow_pos_of_pos (hf_pos x hx) r) hfr_bdd
  have h1 : upperBoundConst S f ≤ (upperBoundConst S fr) ^ r⁻¹ := by
    refine csInf_le ⟨0, fun _ hd ↦ le_of_lt hd.1⟩ ⟨Real.rpow_pos_of_pos hd r⁻¹, fun x hx ↦ ?_⟩
    have hx_nonneg : 0 ≤ f x := le_of_lt (hf_pos x hx)
    have hpow : (f x) ^ r ≤ upperBoundConst S fr := by
      rw [← hfr x hx]; exact le_upperBoundConst hfr_bdd hx
    calc
      f x = ((f x) ^ r) ^ r⁻¹ := (Real.rpow_rpow_inv hx_nonneg (ne_of_gt hr)).symm
      _ ≤ (upperBoundConst S fr) ^ r⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg hx_nonneg r) hpow (inv_nonneg.mpr (le_of_lt hr))
  have hge : (upperBoundConst S f) ^ r ≤ upperBoundConst S fr := by
    calc
      (upperBoundConst S f) ^ r ≤ ((upperBoundConst S fr) ^ r⁻¹) ^ r :=
        Real.rpow_le_rpow (le_of_lt hc) h1 (le_of_lt hr)
      _ = upperBoundConst S fr := Real.rpow_inv_rpow (le_of_lt hd) (ne_of_gt hr)
  exact le_antisymm hle hge

/-- For nonempty `X` with positive entries and `α ∈ BR(X)`, the optimal bounding constant
`f_X(α)` is strictly positive. -/
lemma optimalConst_pos {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hX_ne : X.Nonempty) (hX_pos : ∀ p ∈ X, ∀ i j, 0 < p i j)
    {α : UpperIndex n → ℝ} (hα : α ∈ boundedRatios X) :
    0 < optimalConst X α :=
  upperBoundConst_pos hX_ne (fun p hp ↦ ratioMonomial_pos (hX_pos p hp) α) hα

/-- Every matrix `p ∈ X` satisfies `p^α ≤ f_X(α)` when `α ∈ BR(X)`. -/
lemma ratioMonomial_le_optimalConst {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {α : UpperIndex n → ℝ} (hα : α ∈ boundedRatios X)
    {p : Matrix (Fin n) (Fin n) ℝ} (hp : p ∈ X) :
    ratioMonomial p α ≤ optimalConst X α :=
  le_upperBoundConst hα hp

/-- Characterization of `f_X(α) ≤ c` for `0 < c` and `α ∈ BR(X)`. -/
lemma optimalConst_le_iff {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {α : UpperIndex n → ℝ} (hα : α ∈ boundedRatios X) {c : ℝ} (hc : 0 < c) :
    optimalConst X α ≤ c ↔ ∀ p ∈ X, ratioMonomial p α ≤ c :=
  upperBoundConst_le_iff hα hc

private lemma smul_mem_boundedRatios {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hX_pos : ∀ p ∈ X, ∀ i j, 0 < p i j)
    {α : UpperIndex n → ℝ} (hα : α ∈ boundedRatios X) {r : ℝ} (hr : 0 ≤ r) :
    r • α ∈ boundedRatios X := by
  obtain ⟨C, hC, hb⟩ := hα
  refine ⟨C ^ r, Real.rpow_pos_of_pos hC r, fun p hp ↦ ?_⟩
  rw [ratioMonomial_smul (hX_pos p hp) r α]
  exact Real.rpow_le_rpow (le_of_lt (ratioMonomial_pos (hX_pos p hp) α)) (hb p hp) hr

/-- Log-subadditivity `f_X(α + β) ≤ f_X(α) f_X(β)` on `BR(X)`. -/
lemma optimalConst_add_le {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hX_ne : X.Nonempty) (hX_pos : ∀ p ∈ X, ∀ i j, 0 < p i j)
    {α β : UpperIndex n → ℝ} (hα : α ∈ boundedRatios X) (hβ : β ∈ boundedRatios X) :
    optimalConst X (α + β) ≤ optimalConst X α * optimalConst X β :=
  upperBoundConst_mul_le hX_ne (fun p hp ↦ ratioMonomial_pos (hX_pos p hp) α)
    (fun p hp ↦ ratioMonomial_pos (hX_pos p hp) β)
    (fun p hp ↦ ratioMonomial_add (hX_pos p hp) α β) hα hβ

/-- Positive homogeneity `f_X(r • α) = f_X(α)^r` for `r > 0` on `BR(X)`. -/
lemma optimalConst_smul {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hX_ne : X.Nonempty) (hX_pos : ∀ p ∈ X, ∀ i j, 0 < p i j)
    {α : UpperIndex n → ℝ} (hα : α ∈ boundedRatios X) {r : ℝ} (hr : 0 < r) :
    optimalConst X (r • α) = (optimalConst X α) ^ r :=
  upperBoundConst_rpow hX_ne (fun p hp ↦ ratioMonomial_pos (hX_pos p hp) α) hr
    (fun p hp ↦ ratioMonomial_smul (hX_pos p hp) r α) hα

/-- Log-convexity `f_X(a • α + b • β) ≤ f_X(α)^a f_X(β)^b` for `a, b > 0` on `BR(X)`. -/
lemma optimalConst_convex_comb_le {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hX_ne : X.Nonempty) (hX_pos : ∀ p ∈ X, ∀ i j, 0 < p i j)
    {α β : UpperIndex n → ℝ} (hα : α ∈ boundedRatios X) (hβ : β ∈ boundedRatios X)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    optimalConst X (a • α + b • β) ≤ (optimalConst X α) ^ a * (optimalConst X β) ^ b := by
  calc
    optimalConst X (a • α + b • β) ≤ optimalConst X (a • α) * optimalConst X (b • β) :=
      optimalConst_add_le hX_ne hX_pos
        (smul_mem_boundedRatios hX_pos hα (le_of_lt ha))
        (smul_mem_boundedRatios hX_pos hβ (le_of_lt hb))
    _ = (optimalConst X α) ^ a * (optimalConst X β) ^ b := by
      rw [optimalConst_smul hX_ne hX_pos hα ha, optimalConst_smul hX_ne hX_pos hβ hb]

/-- Subadditivity of `log f_X`: `log f_X(α + β) ≤ log f_X(α) + log f_X(β)` on `BR(X)`. -/
lemma log_optimalConst_add_le {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hX_ne : X.Nonempty) (hX_pos : ∀ p ∈ X, ∀ i j, 0 < p i j)
    {α β : UpperIndex n → ℝ} (hα : α ∈ boundedRatios X) (hβ : β ∈ boundedRatios X) :
    Real.log (optimalConst X (α + β)) ≤
      Real.log (optimalConst X α) + Real.log (optimalConst X β) := by
  have h1 := optimalConst_pos hX_ne hX_pos hα
  have h2 := optimalConst_pos hX_ne hX_pos hβ
  have h12 := optimalConst_pos hX_ne hX_pos ((boundedRatiosCone X hX_pos).add_mem hα hβ)
  rw [← Real.log_mul (ne_of_gt h1) (ne_of_gt h2)]
  exact Real.log_le_log h12 (optimalConst_add_le hX_ne hX_pos hα hβ)

/-- Degree-1 positive homogeneity of `log f_X`: `log f_X(r • α) = r * log f_X(α)` for `r > 0`. -/
lemma log_optimalConst_smul {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hX_ne : X.Nonempty) (hX_pos : ∀ p ∈ X, ∀ i j, 0 < p i j)
    {α : UpperIndex n → ℝ} (hα : α ∈ boundedRatios X) {r : ℝ} (hr : 0 < r) :
    Real.log (optimalConst X (r • α)) = r * Real.log (optimalConst X α) := by
  rw [optimalConst_smul hX_ne hX_pos hα hr,
    Real.log_rpow (optimalConst_pos hX_ne hX_pos hα)]

private lemma optimalReducedConst_eq_upperBoundConst {n : ℕ}
    (X : Set (Matrix (Fin n) (Fin n) ℝ)) (α : StrictUpperIndex n → ℝ) :
    optimalReducedConst X α =
      upperBoundConst { p ∈ X | ∀ i, p i i = 1 } (fun p ↦ reducedMonomial p α) := by
  rw [optimalReducedConst_def]
  congr 1; ext c
  simp only [Set.mem_ofPred_eq, and_imp]

private lemma reducedBoundedRatios_iff_forall_sub {n : ℕ}
    {X : Set (Matrix (Fin n) (Fin n) ℝ)} {α : StrictUpperIndex n → ℝ} :
    α ∈ reducedBoundedRatios X ↔
      ∃ c : ℝ, 0 < c ∧ ∀ p ∈ { p ∈ X | ∀ i, p i i = 1 }, reducedMonomial p α ≤ c := by
  simp only [Set.mem_ofPred_eq, and_imp]
  rfl

/-- For `X` with nonempty normalized slice and positive entries, `\underline{f}_X(α) > 0`
for `α ∈ \underline{BR}(X)`. -/
lemma optimalReducedConst_pos {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hX_norm : { p ∈ X | ∀ i, p i i = 1 }.Nonempty)
    (hX_pos : ∀ p ∈ X, ∀ i j, 0 < p i j)
    {α : StrictUpperIndex n → ℝ} (hα : α ∈ reducedBoundedRatios X) :
    0 < optimalReducedConst X α := by
  rw [optimalReducedConst_eq_upperBoundConst]
  exact upperBoundConst_pos hX_norm (fun p hp ↦ reducedMonomial_pos (hX_pos p hp.1) α)
    (reducedBoundedRatios_iff_forall_sub.mp hα)

/-- Every normalized matrix `p ∈ X` satisfies `\prod_{i < j} p_{ij}^{α_{ij}} ≤ \underline{f}_X(α)`
when `α ∈ \underline{BR}(X)`. -/
lemma reducedMonomial_le_optimalReducedConst {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {α : StrictUpperIndex n → ℝ} (hα : α ∈ reducedBoundedRatios X)
    {p : Matrix (Fin n) (Fin n) ℝ} (hp : p ∈ X) (hdiag : ∀ i, p i i = 1) :
    reducedMonomial p α ≤ optimalReducedConst X α := by
  rw [optimalReducedConst_eq_upperBoundConst]
  exact le_upperBoundConst (S := { p ∈ X | ∀ i, p i i = 1 })
    (reducedBoundedRatios_iff_forall_sub.mp hα) ⟨hp, hdiag⟩

/-- Characterization of `\underline{f}_X(α) ≤ c` for `0 < c` and `α ∈ \underline{BR}(X)`. -/
lemma optimalReducedConst_le_iff {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    {α : StrictUpperIndex n → ℝ} (hα : α ∈ reducedBoundedRatios X) {c : ℝ} (hc : 0 < c) :
    optimalReducedConst X α ≤ c ↔
      ∀ p ∈ X, (∀ i, p i i = 1) → reducedMonomial p α ≤ c := by
  rw [optimalReducedConst_eq_upperBoundConst,
    upperBoundConst_le_iff (reducedBoundedRatios_iff_forall_sub.mp hα) hc]
  simp only [Set.mem_ofPred_eq, and_imp]

private lemma smul_mem_reducedBoundedRatios {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hX_pos : ∀ p ∈ X, ∀ i j, 0 < p i j)
    {α : StrictUpperIndex n → ℝ} (hα : α ∈ reducedBoundedRatios X) {r : ℝ} (hr : 0 ≤ r) :
    r • α ∈ reducedBoundedRatios X := by
  obtain ⟨C, hC, hb⟩ := hα
  refine ⟨C ^ r, Real.rpow_pos_of_pos hC r, fun p hp hdiag ↦ ?_⟩
  rw [reducedMonomial_smul (hX_pos p hp) r α]
  exact Real.rpow_le_rpow (le_of_lt (reducedMonomial_pos (hX_pos p hp) α)) (hb p hp hdiag) hr

/-- Log-subadditivity `\underline{f}_X(α + β) ≤ \underline{f}_X(α) \underline{f}_X(β)` on
`\underline{BR}(X)`. -/
lemma optimalReducedConst_add_le {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hX_norm : { p ∈ X | ∀ i, p i i = 1 }.Nonempty)
    (hX_pos : ∀ p ∈ X, ∀ i j, 0 < p i j)
    {α β : StrictUpperIndex n → ℝ}
    (hα : α ∈ reducedBoundedRatios X) (hβ : β ∈ reducedBoundedRatios X) :
    optimalReducedConst X (α + β) ≤ optimalReducedConst X α * optimalReducedConst X β := by
  simp only [optimalReducedConst_eq_upperBoundConst]
  exact upperBoundConst_mul_le hX_norm
    (fun p hp ↦ reducedMonomial_pos (hX_pos p hp.1) α)
    (fun p hp ↦ reducedMonomial_pos (hX_pos p hp.1) β)
    (fun p hp ↦ reducedMonomial_add (hX_pos p hp.1) α β)
    (reducedBoundedRatios_iff_forall_sub.mp hα)
    (reducedBoundedRatios_iff_forall_sub.mp hβ)

/-- Positive homogeneity `\underline{f}_X(r • α) = \underline{f}_X(α)^r` for `r > 0` on
`\underline{BR}(X)`. -/
lemma optimalReducedConst_smul {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hX_norm : { p ∈ X | ∀ i, p i i = 1 }.Nonempty)
    (hX_pos : ∀ p ∈ X, ∀ i j, 0 < p i j)
    {α : StrictUpperIndex n → ℝ} (hα : α ∈ reducedBoundedRatios X) {r : ℝ} (hr : 0 < r) :
    optimalReducedConst X (r • α) = (optimalReducedConst X α) ^ r := by
  simp only [optimalReducedConst_eq_upperBoundConst]
  exact upperBoundConst_rpow hX_norm (fun p hp ↦ reducedMonomial_pos (hX_pos p hp.1) α) hr
    (fun p hp ↦ reducedMonomial_smul (hX_pos p hp.1) r α)
    (reducedBoundedRatios_iff_forall_sub.mp hα)

/-- Log-convexity `\underline{f}_X(a • α + b • β) ≤ \underline{f}_X(α)^a \underline{f}_X(β)^b`
for `a, b > 0` on `\underline{BR}(X)`. -/
lemma optimalReducedConst_convex_comb_le {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hX_norm : { p ∈ X | ∀ i, p i i = 1 }.Nonempty)
    (hX_pos : ∀ p ∈ X, ∀ i j, 0 < p i j)
    {α β : StrictUpperIndex n → ℝ}
    (hα : α ∈ reducedBoundedRatios X) (hβ : β ∈ reducedBoundedRatios X)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    optimalReducedConst X (a • α + b • β) ≤
      (optimalReducedConst X α) ^ a * (optimalReducedConst X β) ^ b := by
  calc
    optimalReducedConst X (a • α + b • β)
        ≤ optimalReducedConst X (a • α) * optimalReducedConst X (b • β) :=
      optimalReducedConst_add_le hX_norm hX_pos
        (smul_mem_reducedBoundedRatios hX_pos hα (le_of_lt ha))
        (smul_mem_reducedBoundedRatios hX_pos hβ (le_of_lt hb))
    _ = (optimalReducedConst X α) ^ a * (optimalReducedConst X β) ^ b := by
      rw [optimalReducedConst_smul hX_norm hX_pos hα ha,
        optimalReducedConst_smul hX_norm hX_pos hβ hb]

/-! ### Antitonicity and Uniform Hausdorff Approximation (Lemma 3.5) -/

/-- Antitonicity of `BR(X)` with respect to set inclusion. -/
lemma boundedRatios_anti {n : ℕ} {X Y : Set (Matrix (Fin n) (Fin n) ℝ)} (hXY : X ⊆ Y) :
    boundedRatios Y ⊆ boundedRatios X :=
  fun _ ⟨c, hc, hb⟩ ↦ ⟨c, hc, fun p hp ↦ hb p (hXY hp)⟩

/-- Antitonicity of `\underline{BR}(X)` with respect to set inclusion. -/
lemma reducedBoundedRatios_anti {n : ℕ} {X Y : Set (Matrix (Fin n) (Fin n) ℝ)} (hXY : X ⊆ Y) :
    reducedBoundedRatios Y ⊆ reducedBoundedRatios X :=
  fun _ ⟨c, hc, hb⟩ ↦ ⟨c, hc, fun p hp hdiag ↦ hb p (hXY hp) hdiag⟩

/-- Antitonicity of `f_X(α)` with respect to set inclusion. -/
lemma optimalConst_le_of_subset {n : ℕ} {X Y : Set (Matrix (Fin n) (Fin n) ℝ)} (hXY : X ⊆ Y)
    {α : UpperIndex n → ℝ} (hα : α ∈ boundedRatios Y) :
    optimalConst X α ≤ optimalConst Y α :=
  csInf_le_csInf ⟨0, fun _ hd ↦ le_of_lt hd.1⟩ hα fun _ ⟨hc, hb⟩ ↦ ⟨hc, fun p hp ↦ hb p (hXY hp)⟩

/-- Antitonicity of `\underline{f}_X(α)` with respect to set inclusion. -/
lemma optimalReducedConst_le_of_subset {n : ℕ} {X Y : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hXY : X ⊆ Y) {α : StrictUpperIndex n → ℝ} (hα : α ∈ reducedBoundedRatios Y) :
    optimalReducedConst X α ≤ optimalReducedConst Y α :=
  csInf_le_csInf ⟨0, fun _ hd ↦ le_of_lt hd.1⟩ hα
    fun _ ⟨hc, hb⟩ ↦ ⟨hc, fun p hp hdiag ↦ hb p (hXY hp) hdiag⟩

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma rpow_le_exp_mul_rpow {x y c r : ℝ} (hy : 0 < y)
    (hlo : Real.exp (-c) * x ≤ y) (hhi : y ≤ x) :
    x ^ r ≤ Real.exp (|r| * |c|) * y ^ r := by
  have hx : 0 < x := lt_of_lt_of_le hy hhi
  by_cases hr : 0 ≤ r
  · have hx_le : x ≤ Real.exp c * y := by
      have hmul := mul_le_mul_of_nonneg_left hlo (Real.exp_nonneg c)
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    calc
      x ^ r ≤ (Real.exp c * y) ^ r := Real.rpow_le_rpow (le_of_lt hx) hx_le hr
      _ = (Real.exp c) ^ r * y ^ r := Real.mul_rpow (Real.exp_nonneg c) (le_of_lt hy)
      _ = Real.exp (r * c) * y ^ r := by rw [← Real.exp_mul, mul_comm c r]
      _ ≤ Real.exp (|r| * |c|) * y ^ r := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hy) r)
        exact Real.exp_le_exp.mpr (by rw [← abs_mul]; exact le_abs_self (r * c))
  · push Not at hr
    calc
      x ^ r ≤ 1 * y ^ r := by
        rw [one_mul]; exact Real.rpow_le_rpow_of_nonpos hy hhi (le_of_lt hr)
      _ ≤ Real.exp (|r| * |c|) * y ^ r :=
        mul_le_mul_of_nonneg_right
          (Real.one_le_exp (mul_nonneg (abs_nonneg r) (abs_nonneg c)))
          (Real.rpow_nonneg (le_of_lt hy) r)

private lemma rpow_le_exp_mul_rpow_two_sided {x y c r : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hlo : Real.exp (-c) * x ≤ y) (hhi : y ≤ Real.exp c * x) :
    x ^ r ≤ Real.exp (|r| * |c|) * y ^ r := by
  by_cases hr : 0 ≤ r
  · have hx_le : x ≤ Real.exp c * y := by
      have hmul := mul_le_mul_of_nonneg_left hlo (Real.exp_nonneg c)
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    calc
      x ^ r ≤ (Real.exp c * y) ^ r := Real.rpow_le_rpow (le_of_lt hx) hx_le hr
      _ = (Real.exp c) ^ r * y ^ r := Real.mul_rpow (Real.exp_nonneg c) (le_of_lt hy)
      _ = Real.exp (r * c) * y ^ r := by rw [← Real.exp_mul, mul_comm c r]
      _ ≤ Real.exp (|r| * |c|) * y ^ r := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hy) r)
        exact Real.exp_le_exp.mpr (by rw [← abs_mul]; exact le_abs_self (r * c))
  · push Not at hr
    have hy_inv : x ^ r ≤ (Real.exp (-c) * y) ^ r := by
      have hmul := mul_le_mul_of_nonneg_left hhi (Real.exp_nonneg (-c))
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
      exact Real.rpow_le_rpow_of_nonpos (mul_pos (Real.exp_pos _) hy) hmul (le_of_lt hr)
    calc
      x ^ r ≤ (Real.exp (-c) * y) ^ r := hy_inv
      _ = (Real.exp (-c)) ^ r * y ^ r := Real.mul_rpow (Real.exp_nonneg (-c)) (le_of_lt hy)
      _ = Real.exp ((-r) * c) * y ^ r := by rw [← Real.exp_mul]; congr 2; ring
      _ ≤ Real.exp (|r| * |c|) * y ^ r := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hy) r)
        exact Real.exp_le_exp.mpr (by rw [← abs_neg r, ← abs_mul]; exact le_abs_self ((-r) * c))

/-- If `X ⊆ Y` are sets of positive-entry matrices such that every `p ∈ Y` admits `p' ∈ X`
satisfying `e^{-c} p_{ij} ≤ p'_{ij} ≤ p_{ij}`, then `BR(X) = BR(Y)`. -/
theorem boundedRatios_eq_of_uniform_bound {n : ℕ} {X Y : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hXY : X ⊆ Y) (hY_pos : ∀ p ∈ Y, ∀ i j, 0 < p i j)
    (happrox : ∃ c : ℝ, ∀ p ∈ Y, ∃ p' ∈ X,
      ∀ i j, Real.exp (-c) * p i j ≤ p' i j ∧ p' i j ≤ p i j) :
    boundedRatios X = boundedRatios Y := by
  apply Set.Subset.antisymm _ (boundedRatios_anti hXY)
  obtain ⟨c, hc⟩ := happrox
  intro α ⟨C, hC, hb⟩
  let K : ℝ := ∏ e : UpperIndex n, Real.exp (|α e| * |c|)
  have hK_pos : 0 < K := Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  refine ⟨K * C, mul_pos hK_pos hC, fun p hp ↦ ?_⟩
  obtain ⟨p', hp'X, hpp'⟩ := hc p hp
  have hprod : ratioMonomial p α ≤ K * ratioMonomial p' α := by
    rw [ratioMonomial_def, ratioMonomial_def]
    dsimp only [K]
    rw [← Finset.prod_mul_distrib]
    exact finset_prod_le_prod_nonneg Finset.univ
      (fun e _ ↦ le_of_lt (Real.rpow_pos_of_pos (hY_pos p hp _ _) _))
      (fun e _ ↦ rpow_le_exp_mul_rpow (hY_pos p' (hXY hp'X) _ _)
        (hpp' e.1.1 e.1.2).1 (hpp' e.1.1 e.1.2).2)
  exact le_trans hprod (mul_le_mul_of_nonneg_left (hb p' hp'X) (le_of_lt hK_pos))

/-- If `X ⊆ Y` have normalized slices such that every normalized `p ∈ Y` admits normalized
`p' ∈ X` satisfying `e^{-c} p_{ij} ≤ p'_{ij} ≤ p_{ij}`, then
`\underline{BR}(X) = \underline{BR}(Y)`. -/
theorem reducedBoundedRatios_eq_of_uniform_bound {n : ℕ} {X Y : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hXY : X ⊆ Y) (hY_pos : ∀ p ∈ Y, ∀ i j, 0 < p i j)
    (happrox : ∃ c : ℝ, ∀ p ∈ Y, (∀ i, p i i = 1) →
      ∃ p' ∈ X, (∀ i, p' i i = 1) ∧ ∀ i j, Real.exp (-c) * p i j ≤ p' i j ∧ p' i j ≤ p i j) :
    reducedBoundedRatios X = reducedBoundedRatios Y := by
  apply Set.Subset.antisymm _ (reducedBoundedRatios_anti hXY)
  obtain ⟨c, hc⟩ := happrox
  intro α ⟨C, hC, hb⟩
  let K : ℝ := ∏ e : StrictUpperIndex n, Real.exp (|α e| * |c|)
  have hK_pos : 0 < K := Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  refine ⟨K * C, mul_pos hK_pos hC, fun p hp hdiag ↦ ?_⟩
  obtain ⟨p', hp'X, hp'diag, hpp'⟩ := hc p hp hdiag
  have hprod : reducedMonomial p α ≤ K * reducedMonomial p' α := by
    rw [reducedMonomial_def, reducedMonomial_def]
    dsimp only [K]
    rw [← Finset.prod_mul_distrib]
    exact finset_prod_le_prod_nonneg Finset.univ
      (fun e _ ↦ le_of_lt (Real.rpow_pos_of_pos (hY_pos p hp _ _) _))
      (fun e _ ↦ rpow_le_exp_mul_rpow (hY_pos p' (hXY hp'X) _ _)
        (hpp' e.1.1 e.1.2).1 (hpp' e.1.1 e.1.2).2)
  exact le_trans hprod (mul_le_mul_of_nonneg_left (hb p' hp'X hp'diag) (le_of_lt hK_pos))

/-- Two-sided multiplicative Hausdorff invariance for `\underline{BR}`: if `X ⊆ Y` have normalized
slices within two-sided multiplicative factor `e^c`, then
`\underline{BR}(X) = \underline{BR}(Y)`. -/
theorem reducedBoundedRatios_eq_of_two_sided_bound {n : ℕ} {X Y : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hXY : X ⊆ Y) (hY_pos : ∀ p ∈ Y, ∀ i j, 0 < p i j)
    (happrox : ∃ c : ℝ, ∀ p ∈ Y, (∀ i, p i i = 1) →
      ∃ p' ∈ X, (∀ i, p' i i = 1) ∧
        ∀ i j, Real.exp (-c) * p i j ≤ p' i j ∧ p' i j ≤ Real.exp c * p i j) :
    reducedBoundedRatios X = reducedBoundedRatios Y := by
  apply Set.Subset.antisymm _ (reducedBoundedRatios_anti hXY)
  obtain ⟨c, hc⟩ := happrox
  intro α ⟨C, hC, hb⟩
  let K : ℝ := ∏ e : StrictUpperIndex n, Real.exp (|α e| * |c|)
  have hK_pos : 0 < K := Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  refine ⟨K * C, mul_pos hK_pos hC, fun p hp hdiag ↦ ?_⟩
  obtain ⟨p', hp'X, hp'diag, hpp'⟩ := hc p hp hdiag
  have hprod : reducedMonomial p α ≤ K * reducedMonomial p' α := by
    rw [reducedMonomial_def, reducedMonomial_def]
    dsimp only [K]
    rw [← Finset.prod_mul_distrib]
    exact finset_prod_le_prod_nonneg Finset.univ
      (fun e _ ↦ le_of_lt (Real.rpow_pos_of_pos (hY_pos p hp _ _) _))
      (fun e _ ↦ rpow_le_exp_mul_rpow_two_sided (hY_pos p hp _ _) (hY_pos p' (hXY hp'X) _ _)
        (hpp' e.1.1 e.1.2).1 (hpp' e.1.1 e.1.2).2)
  exact le_trans hprod (mul_le_mul_of_nonneg_left (hb p' hp'X hp'diag) (le_of_lt hK_pos))

/-- Two-sided multiplicative Hausdorff invariance for `BR`: if `X ⊆ Y`
are sets of positive-entry matrices such that every `p ∈ Y` admits `p' ∈ X` satisfying
`e^{-c} p_{ij} ≤ p'_{ij} ≤ e^c p_{ij}`, then `BR(X) = BR(Y)`. -/
theorem boundedRatios_eq_of_two_sided_bound {n : ℕ} {X Y : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hXY : X ⊆ Y) (hY_pos : ∀ p ∈ Y, ∀ i j, 0 < p i j)
    (happrox : ∃ c : ℝ, ∀ p ∈ Y, ∃ p' ∈ X,
      ∀ i j, Real.exp (-c) * p i j ≤ p' i j ∧ p' i j ≤ Real.exp c * p i j) :
    boundedRatios X = boundedRatios Y := by
  apply Set.Subset.antisymm _ (boundedRatios_anti hXY)
  obtain ⟨c, hc⟩ := happrox
  intro α ⟨C, hC, hb⟩
  let K : ℝ := ∏ e : UpperIndex n, Real.exp (|α e| * |c|)
  have hK_pos : 0 < K := Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  refine ⟨K * C, mul_pos hK_pos hC, fun p hp ↦ ?_⟩
  obtain ⟨p', hp'X, hpp'⟩ := hc p hp
  have hprod : ratioMonomial p α ≤ K * ratioMonomial p' α := by
    rw [ratioMonomial_def, ratioMonomial_def]
    dsimp only [K]
    rw [← Finset.prod_mul_distrib]
    exact finset_prod_le_prod_nonneg Finset.univ
      (fun e _ ↦ le_of_lt (Real.rpow_pos_of_pos (hY_pos p hp _ _) _))
      (fun e _ ↦ rpow_le_exp_mul_rpow_two_sided (hY_pos p hp _ _) (hY_pos p' (hXY hp'X) _ _)
        (hpp' e.1.1 e.1.2).1 (hpp' e.1.1 e.1.2).2)
  exact le_trans hprod (mul_le_mul_of_nonneg_left (hb p' hp'X) (le_of_lt hK_pos))

/-! ### Scaling Action of `(ℝ_{>0})^n`, Balancing Condition, and Inverse Lifting -/

/-- The scaling action `(c_1, …, c_n) ⋅ (p_{ij}) := (c_i c_j p_{ij})` of `(ℝ_{>0})^n` on
`n × n` matrices. -/
def scaleMatrix {n : ℕ} (c : Fin n → ℝ) (p : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ c i * c j * p i j

@[simp]
lemma scaleMatrix_apply {n : ℕ} (c : Fin n → ℝ) (p : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    scaleMatrix c p i j = c i * c j * p i j :=
  rfl

lemma scaleMatrix_pos {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    {p : Matrix (Fin n) (Fin n) ℝ} (hp : ∀ i j, 0 < p i j) :
    ∀ i j, 0 < scaleMatrix c p i j :=
  fun i j ↦ mul_pos (mul_pos (hc i) (hc j)) (hp i j)

private lemma rpow_finset_sum {ι : Type*} (s : Finset ι) {x : ℝ} (hx : 0 < x) (f : ι → ℝ) :
    x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Real.rpow_add hx, ih]

private lemma sum_indicator_upperIndex {n : ℕ} (α : UpperIndex n → ℝ) (i : Fin n) :
    (∑ e : UpperIndex n,
      ((if e.1.1 = i then α e else 0) + (if e.1.2 = i then α e else 0))) =
    2 * α (UpperIndex.ofPair i i) + ∑ j ∈ Finset.univ.erase i, α (UpperIndex.ofPair i j) := by
  classical
  let w : UpperIndex n → ℝ := fun e ↦
    (if e.1.1 = i then α e else 0) + (if e.1.2 = i then α e else 0)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : UpperIndex n ↦ e.1.1 = e.1.2) w]
  have hdiag :
      (∑ e ∈ Finset.univ.filter (fun e : UpperIndex n ↦ e.1.1 = e.1.2), w e) =
      2 * α (UpperIndex.ofPair i i) := by
    rw [Finset.sum_eq_single (UpperIndex.ofPair i i)]
    · simp [w, two_mul]
    · intro e he hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hi1 : e.1.1 ≠ i := by
        intro h1; apply hne; rw [UpperIndex.ofPair_self]
        exact Subtype.ext (Prod.ext h1 (he.symm.trans h1))
      have hi2 : e.1.2 ≠ i := fun h2 ↦ hi1 (he.trans h2)
      simp [w, hi1, hi2]
    · intro hnot; exact False.elim (hnot (by simp))
  let S_off : Finset (UpperIndex n) :=
    Finset.univ.filter (fun e : UpperIndex n ↦ e.1.1 ≠ e.1.2 ∧ (e.1.1 = i ∨ e.1.2 = i))
  have hoff_sub :
      (∑ e ∈ Finset.univ.filter (fun e : UpperIndex n ↦ ¬e.1.1 = e.1.2), w e) =
      ∑ e ∈ S_off, w e := by
    refine (Finset.sum_subset (fun e he ↦ ?_) (fun e he hnot ↦ ?_)).symm
    · dsimp only [S_off] at he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact he.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      dsimp only [S_off] at hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      have hnor : ¬(e.1.1 = i ∨ e.1.2 = i) := fun hor ↦ hnot ⟨he, hor⟩
      rw [not_or] at hnor
      simp [w, hnor.1, hnor.2]
  have hoff_bij :
      (∑ j ∈ Finset.univ.erase i, α (UpperIndex.ofPair i j)) = ∑ e ∈ S_off, w e := by
    refine Finset.sum_nbij (fun j ↦ UpperIndex.ofPair i j) ?_ ?_ ?_ ?_
    · intro j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      dsimp only [S_off]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · simp [UpperIndex.ofPair_of_le (le_of_lt hlt), hij]
      · simp [UpperIndex.ofPair_of_gt hgt, hij.symm]
    · intro j₁ hj₁ j₂ hj₂ h_eq
      have h1 : i ≠ j₁ := (Finset.ne_of_mem_erase hj₁).symm
      have h2 : i ≠ j₂ := (Finset.ne_of_mem_erase hj₂).symm
      rcases lt_or_gt_of_ne h1 with hlt₁ | hgt₁ <;> rcases lt_or_gt_of_ne h2 with hlt₂ | hgt₂
      · simp only [UpperIndex.ofPair_of_le (le_of_lt hlt₁), UpperIndex.ofPair_of_le (le_of_lt hlt₂),
          Subtype.mk.injEq, Prod.mk.injEq] at h_eq; exact h_eq.2
      · simp only [UpperIndex.ofPair_of_le (le_of_lt hlt₁), UpperIndex.ofPair_of_gt hgt₂,
          Subtype.mk.injEq, Prod.mk.injEq] at h_eq; exact False.elim (ne_of_gt hgt₂ h_eq.1)
      · simp only [UpperIndex.ofPair_of_gt hgt₁, UpperIndex.ofPair_of_le (le_of_lt hlt₂),
          Subtype.mk.injEq, Prod.mk.injEq] at h_eq; exact False.elim (ne_of_lt hgt₁ h_eq.1)
      · simp only [UpperIndex.ofPair_of_gt hgt₁, UpperIndex.ofPair_of_gt hgt₂,
          Subtype.mk.injEq, Prod.mk.injEq] at h_eq; exact h_eq.1
    · intro e he
      dsimp only [S_off] at he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he.2 with h1 | h2
      · refine ⟨e.1.2, Finset.mem_erase.mpr ⟨fun h ↦ he.1 (h1.trans h.symm), Finset.mem_univ _⟩, ?_⟩
        dsimp only; rw [← h1, UpperIndex.ofPair_of_le e.2]
      · refine ⟨e.1.1, Finset.mem_erase.mpr ⟨fun h ↦ he.1 (h.trans h2.symm), Finset.mem_univ _⟩, ?_⟩
        dsimp only; rw [← h2, UpperIndex.ofPair_of_gt (lt_of_le_of_ne e.2 he.1)]
    · intro j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · simp [w, UpperIndex.ofPair_of_le (le_of_lt hlt), hij.symm]
      · simp [w, UpperIndex.ofPair_of_gt hgt, hij.symm]
  rw [hdiag, hoff_sub, ← hoff_bij]

/-- Transformation law for `ratioMonomial` under the scaling action of `(ℝ_{>0})^n`. -/
theorem ratioMonomial_scaleMatrix {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    {p : Matrix (Fin n) (Fin n) ℝ} (hp : ∀ i j, 0 < p i j) (α : UpperIndex n → ℝ) :
    ratioMonomial (scaleMatrix c p) α =
      (∏ i : Fin n,
        (c i) ^ (2 * α (UpperIndex.ofPair i i) +
          ∑ j ∈ Finset.univ.erase i, α (UpperIndex.ofPair i j))) *
        ratioMonomial p α := by
  have hfactor :
      (∏ e : UpperIndex n, (c e.1.1) ^ (α e) * (c e.1.2) ^ (α e)) =
      ∏ i : Fin n,
        (c i) ^ (2 * α (UpperIndex.ofPair i i) +
          ∑ j ∈ Finset.univ.erase i, α (UpperIndex.ofPair i j)) := by
    have h1 : ∀ e : UpperIndex n,
        (c e.1.1) ^ (α e) * (c e.1.2) ^ (α e) =
        ∏ i : Fin n,
          (c i) ^ ((if e.1.1 = i then α e else 0) + (if e.1.2 = i then α e else 0)) := by
      intro e
      simp only [Real.rpow_add (hc _), Finset.prod_mul_distrib]
      have ha : (∏ i : Fin n, (c i) ^ (if e.1.1 = i then α e else 0)) = (c e.1.1) ^ (α e) := by
        rw [Finset.prod_eq_single e.1.1]
        · simp
        · intro i _ hne; simp [Ne.symm hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      have hb : (∏ i : Fin n, (c i) ^ (if e.1.2 = i then α e else 0)) = (c e.1.2) ^ (α e) := by
        rw [Finset.prod_eq_single e.1.2]
        · simp
        · intro i _ hne; simp [Ne.symm hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      rw [ha, hb]
    simp_rw [h1]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← rpow_finset_sum Finset.univ (hc i), sum_indicator_upperIndex]
  rw [← hfactor, ratioMonomial_def, ratioMonomial_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [scaleMatrix_apply,
    Real.mul_rpow (mul_nonneg (le_of_lt (hc e.1.1)) (le_of_lt (hc e.1.2)))
      (le_of_lt (hp e.1.1 e.1.2)),
    Real.mul_rpow (le_of_lt (hc e.1.1)) (le_of_lt (hc e.1.2))]

/-- Every bounded ratio `α ∈ BR(X)` on a nonempty scaling-stable set `X` satisfies the balancing
equation `2 α_{ii} = - ∑_{j ≠ i} α_{ij}` for all `i`. -/
theorem balancing_of_mem_boundedRatios {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hX_ne : X.Nonempty) (hX_pos : ∀ p ∈ X, ∀ i j, 0 < p i j)
    (hX_scale : ∀ c : Fin n → ℝ, (∀ i, 0 < c i) → ∀ p ∈ X, scaleMatrix c p ∈ X)
    {α : UpperIndex n → ℝ} (hα : α ∈ boundedRatios X) (i : Fin n) :
    2 * α (UpperIndex.ofPair i i) =
      - ∑ j ∈ Finset.univ.erase i, α (UpperIndex.ofPair i j) := by
  obtain ⟨p₀, hp₀⟩ := hX_ne
  obtain ⟨C, _, hb⟩ := hα
  let s : ℝ :=
    2 * α (UpperIndex.ofPair i i) + ∑ j ∈ Finset.univ.erase i, α (UpperIndex.ofPair i j)
  suffices hs : s = 0 by linarith
  by_contra hs_ne
  have hm₀ : 0 < ratioMonomial p₀ α := ratioMonomial_pos (hX_pos p₀ hp₀) α
  let M : ℝ := max 1 (C / ratioMonomial p₀ α) + 1
  have hM_pos : 0 < M := by positivity
  let t : ℝ := M ^ s⁻¹
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hM_pos s⁻¹
  let c : Fin n → ℝ := fun k ↦ if k = i then t else 1
  have hc_pos : ∀ k, 0 < c k := fun k ↦ by dsimp [c]; split_ifs; exacts [ht_pos, zero_lt_one]
  have hprod_c :
      (∏ k : Fin n,
        (c k) ^ (2 * α (UpperIndex.ofPair k k) +
          ∑ j ∈ Finset.univ.erase k, α (UpperIndex.ofPair k j))) = t ^ s := by
    rw [Finset.prod_eq_single i]
    · simp [c, s]
    · intro k _ hki; simp [c, hki]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  have hbound : t ^ s * ratioMonomial p₀ α ≤ C := by
    rw [← hprod_c, ← ratioMonomial_scaleMatrix hc_pos (hX_pos p₀ hp₀) α]
    exact hb (scaleMatrix c p₀) (hX_scale c hc_pos p₀ hp₀)
  have hts_le : t ^ s ≤ C / ratioMonomial p₀ α := (le_div_iff₀ hm₀).mpr hbound
  have hts_eq : t ^ s = M := Real.rpow_inv_rpow (le_of_lt hM_pos) hs_ne
  have hlt : C / ratioMonomial p₀ α < M :=
    lt_of_le_of_lt (le_max_right 1 (C / ratioMonomial p₀ α)) (lt_add_one _)
  linarith

/-- Inverse lifting `\underline{BR}(X) → BR(X)` extending `β ∈ ℝ^{\binom{n}{2}}` by
`α_{ii} = -\frac{1}{2} ∑_{j ≠ i} β_{ij}` so that the balancing condition holds. -/
noncomputable def liftReducedRatio {n : ℕ} (β : StrictUpperIndex n → ℝ)
    (e : UpperIndex n) : ℝ :=
  if h : e.1.1 = e.1.2 then
    -(1 / 2 : ℝ) * ∑ k ∈ (Finset.univ.erase e.1.1).attach,
      β (StrictUpperIndex.ofPair (Finset.ne_of_mem_erase k.2).symm)
  else
    β ⟨e.1, lt_of_le_of_ne e.2 h⟩

@[simp]
lemma liftReducedRatio_of_lt {n : ℕ} (β : StrictUpperIndex n → ℝ) {i j : Fin n} (hij : i < j) :
    liftReducedRatio β ⟨(i, j), le_of_lt hij⟩ = β ⟨(i, j), hij⟩ := by
  simp [liftReducedRatio, ne_of_lt hij]

lemma liftReducedRatio_ofPair_of_ne {n : ℕ} (β : StrictUpperIndex n → ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    liftReducedRatio β (UpperIndex.ofPair i j) = β (StrictUpperIndex.ofPair hij) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [UpperIndex.ofPair_of_le (le_of_lt hlt), StrictUpperIndex.ofPair_of_lt hlt,
      liftReducedRatio_of_lt]
  · rw [UpperIndex.ofPair_of_gt hgt, StrictUpperIndex.ofPair_of_gt hgt, liftReducedRatio_of_lt]

lemma liftReducedRatio_self {n : ℕ} (β : StrictUpperIndex n → ℝ) (i : Fin n) :
    liftReducedRatio β (UpperIndex.ofPair i i) =
      -(1 / 2 : ℝ) * ∑ k ∈ (Finset.univ.erase i).attach,
        β (StrictUpperIndex.ofPair (Finset.ne_of_mem_erase k.2).symm) := by
  rw [UpperIndex.ofPair_self]; simp [liftReducedRatio]

/-- `liftReducedRatio` bundled as an `ℝ`-linear map
`(StrictUpperIndex n → ℝ) →ₗ[ℝ] (UpperIndex n → ℝ)`. -/
noncomputable def liftReducedRatioLinearMap (n : ℕ) :
    (StrictUpperIndex n → ℝ) →ₗ[ℝ] (UpperIndex n → ℝ) where
  toFun := liftReducedRatio
  map_add' α β := by
    ext e
    simp only [liftReducedRatio, Pi.add_apply]
    split_ifs <;> simp [mul_add, Finset.sum_add_distrib]
  map_smul' c α := by
    ext e
    simp only [liftReducedRatio, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp [Finset.mul_sum, mul_left_comm]

@[simp]
lemma liftReducedRatioLinearMap_apply {n : ℕ} (β : StrictUpperIndex n → ℝ) :
    liftReducedRatioLinearMap n β = liftReducedRatio β :=
  rfl

/-- `liftReducedRatio β` satisfies the balancing condition at every coordinate `i`. -/
lemma two_mul_liftReducedRatio_self {n : ℕ} (β : StrictUpperIndex n → ℝ) (i : Fin n) :
    2 * liftReducedRatio β (UpperIndex.ofPair i i) =
      - ∑ j ∈ Finset.univ.erase i, liftReducedRatio β (UpperIndex.ofPair i j) := by
  rw [liftReducedRatio_self]
  have hsum :
      (∑ k ∈ (Finset.univ.erase i).attach,
        β (StrictUpperIndex.ofPair (Finset.ne_of_mem_erase k.2).symm)) =
      ∑ j ∈ Finset.univ.erase i, liftReducedRatio β (UpperIndex.ofPair i j) := by
    rw [← Finset.sum_attach (Finset.univ.erase i)]
    exact Finset.sum_congr rfl fun j _ ↦
      (liftReducedRatio_ofPair_of_ne β (Finset.ne_of_mem_erase j.2).symm).symm
  rw [hsum]; ring

/-- `offDiagProj` is a left inverse to `liftReducedRatio`. -/
@[simp]
theorem offDiagProj_liftReducedRatio {n : ℕ} (β : StrictUpperIndex n → ℝ) :
    offDiagProj (liftReducedRatio β) = β := by
  ext ⟨⟨i, j⟩, hij⟩; rw [offDiagProj_apply]; exact liftReducedRatio_of_lt β hij

/-- `liftReducedRatio` recovers any balanced exponent vector `α` from `offDiagProj α`. -/
theorem liftReducedRatio_offDiagProj {n : ℕ} {α : UpperIndex n → ℝ}
    (hbal : ∀ i : Fin n, 2 * α (UpperIndex.ofPair i i) =
      - ∑ j ∈ Finset.univ.erase i, α (UpperIndex.ofPair i j)) :
    liftReducedRatio (offDiagProj α) = α := by
  ext ⟨⟨i, j⟩, hij⟩
  by_cases h : i = j
  · subst h
    have h1 := two_mul_liftReducedRatio_self (offDiagProj α) i
    have h2 := hbal i
    have hsum :
        (∑ k ∈ Finset.univ.erase i,
          liftReducedRatio (offDiagProj α) (UpperIndex.ofPair i k)) =
        ∑ k ∈ Finset.univ.erase i, α (UpperIndex.ofPair i k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
      rw [liftReducedRatio_ofPair_of_ne (offDiagProj α) hik]
      rcases lt_or_gt_of_ne hik with hlt | hgt
      · rw [StrictUpperIndex.ofPair_of_lt hlt, UpperIndex.ofPair_of_le (le_of_lt hlt),
          offDiagProj_apply]
      · rw [StrictUpperIndex.ofPair_of_gt hgt, UpperIndex.ofPair_of_gt hgt, offDiagProj_apply]
    rw [← UpperIndex.ofPair_self i]; linarith
  · simp [liftReducedRatio, h]

/-- For a matrix `p` with unit diagonal, `p^α` equals `\prod_{i < j} p_{ij}^{α_{ij}}`. -/
lemma ratioMonomial_eq_reducedMonomial_of_diag_one {n : ℕ}
    {p : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ i, p i i = 1) (α : UpperIndex n → ℝ) :
    ratioMonomial p α = reducedMonomial p (offDiagProj α) := by
  classical
  rw [ratioMonomial_def, reducedMonomial_def,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : UpperIndex n ↦ e.1.1 = e.1.2)]
  have h1 :
      (∏ e ∈ Finset.univ.filter (fun e : UpperIndex n ↦ e.1.1 = e.1.2),
        (p e.1.1 e.1.2) ^ (α e)) = 1 := by
    refine Finset.prod_eq_one fun e he ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hp1 : p e.1.1 e.1.2 = 1 := by rw [he, hdiag e.1.2]
    simp [hp1]
  rw [h1, one_mul]; symm
  refine Finset.prod_nbij (fun e' : StrictUpperIndex n ↦ (⟨e'.1, le_of_lt e'.2⟩ : UpperIndex n))
    (fun e' _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt e'.2⟩)
    (fun _ _ _ _ h_eq ↦ Subtype.ext (Subtype.mk.inj h_eq))
    (fun e he ↦ ⟨⟨e.1, lt_of_le_of_ne e.2 (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ by rw [offDiagProj_apply])

private noncomputable def diagNormalizeVec {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  fun i ↦ (p i i) ^ (-(1 / 2 : ℝ))

private lemma diagNormalizeVec_pos {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ}
    (hp : ∀ i j, 0 < p i j) (i : Fin n) : 0 < diagNormalizeVec p i :=
  Real.rpow_pos_of_pos (hp i i) _

private lemma scaleMatrix_diagNormalizeVec_diag {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ}
    (hp : ∀ i j, 0 < p i j) (i : Fin n) :
    scaleMatrix (diagNormalizeVec p) p i i = 1 := by
  simp only [scaleMatrix_apply, diagNormalizeVec]
  calc
    (p i i) ^ (-(1 / 2 : ℝ)) * (p i i) ^ (-(1 / 2 : ℝ)) * p i i
        = (p i i) ^ (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) * p i i := by rw [← Real.rpow_add (hp i i)]
    _ = (p i i) ^ (-1 : ℝ) * (p i i) ^ (1 : ℝ) := by norm_num
    _ = (p i i) ^ ((-1 : ℝ) + 1) := by rw [← Real.rpow_add (hp i i)]
    _ = 1 := by simp

private lemma ratioMonomial_liftReducedRatio_eq_reducedMonomial {n : ℕ}
    {p : Matrix (Fin n) (Fin n) ℝ} (hp : ∀ i j, 0 < p i j) (β : StrictUpperIndex n → ℝ) :
    ratioMonomial p (liftReducedRatio β) =
      reducedMonomial (scaleMatrix (diagNormalizeVec p) p) β := by
  have hscale :
      ratioMonomial (scaleMatrix (diagNormalizeVec p) p) (liftReducedRatio β) =
      ratioMonomial p (liftReducedRatio β) := by
    rw [ratioMonomial_scaleMatrix (diagNormalizeVec_pos hp) hp (liftReducedRatio β)]
    have hprod :
        (∏ i : Fin n,
          (diagNormalizeVec p i) ^
            (2 * liftReducedRatio β (UpperIndex.ofPair i i) +
              ∑ j ∈ Finset.univ.erase i, liftReducedRatio β (UpperIndex.ofPair i j))) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have h0 :
          2 * liftReducedRatio β (UpperIndex.ofPair i i) +
            ∑ j ∈ Finset.univ.erase i, liftReducedRatio β (UpperIndex.ofPair i j) = 0 := by
        linarith [two_mul_liftReducedRatio_self β i]
      rw [h0, Real.rpow_zero]
    rw [hprod, one_mul]
  rw [← hscale,
    ratioMonomial_eq_reducedMonomial_of_diag_one (scaleMatrix_diagNormalizeVec_diag hp),
    offDiagProj_liftReducedRatio]

private lemma forall_ratioMonomial_liftReducedRatio_le_iff {n : ℕ}
    {X : Set (Matrix (Fin n) (Fin n) ℝ)} (hX_pos : ∀ p ∈ X, ∀ i j, 0 < p i j)
    (hX_scale : ∀ c : Fin n → ℝ, (∀ i, 0 < c i) → ∀ p ∈ X, scaleMatrix c p ∈ X)
    (β : StrictUpperIndex n → ℝ) (c : ℝ) :
    (∀ p ∈ X, ratioMonomial p (liftReducedRatio β) ≤ c) ↔
      (∀ p ∈ X, (∀ i, p i i = 1) → reducedMonomial p β ≤ c) := by
  constructor
  · intro hb p hp hdiag
    have h := hb p hp
    rwa [ratioMonomial_eq_reducedMonomial_of_diag_one hdiag, offDiagProj_liftReducedRatio] at h
  · intro hb p hp
    rw [ratioMonomial_liftReducedRatio_eq_reducedMonomial (hX_pos p hp) β]
    exact hb _ (hX_scale (diagNormalizeVec p) (diagNormalizeVec_pos (hX_pos p hp)) p hp)
      (scaleMatrix_diagNormalizeVec_diag (hX_pos p hp))

/-- For scaling-stable `X` with positive entries, `liftReducedRatio β ∈ BR(X)` iff
`β ∈ \underline{BR}(X)`. -/
theorem liftReducedRatio_mem_boundedRatios_iff {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hX_pos : ∀ p ∈ X, ∀ i j, 0 < p i j)
    (hX_scale : ∀ c : Fin n → ℝ, (∀ i, 0 < c i) → ∀ p ∈ X, scaleMatrix c p ∈ X)
    (β : StrictUpperIndex n → ℝ) :
    liftReducedRatio β ∈ boundedRatios X ↔ β ∈ reducedBoundedRatios X :=
  ⟨fun ⟨C, hC, hb⟩ ↦
    ⟨C, hC, (forall_ratioMonomial_liftReducedRatio_le_iff hX_pos hX_scale β C).mp hb⟩,
   fun ⟨C, hC, hb⟩ ↦
    ⟨C, hC, (forall_ratioMonomial_liftReducedRatio_le_iff hX_pos hX_scale β C).mpr hb⟩⟩

/-- The off-diagonal projection `π` restricts to a bijection `BR(X) ≃ \underline{BR}(X)` on any
nonempty scaling-stable set `X` of positive-entry matrices, with inverse `liftReducedRatio`. -/
noncomputable def boundedRatiosEquivReduced {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hX_ne : X.Nonempty) (hX_pos : ∀ p ∈ X, ∀ i j, 0 < p i j)
    (hX_scale : ∀ c : Fin n → ℝ, (∀ i, 0 < c i) → ∀ p ∈ X, scaleMatrix c p ∈ X) :
    boundedRatios X ≃ reducedBoundedRatios X where
  toFun α := ⟨offDiagProj α.1, (liftReducedRatio_mem_boundedRatios_iff hX_pos hX_scale _).mp <| by
    rw [liftReducedRatio_offDiagProj (balancing_of_mem_boundedRatios hX_ne hX_pos hX_scale α.2)]
    exact α.2⟩
  invFun β := ⟨liftReducedRatio β.1,
    (liftReducedRatio_mem_boundedRatios_iff hX_pos hX_scale β.1).mpr β.2⟩
  left_inv α := Subtype.ext <|
    liftReducedRatio_offDiagProj (balancing_of_mem_boundedRatios hX_ne hX_pos hX_scale α.2)
  right_inv β := Subtype.ext <| offDiagProj_liftReducedRatio β.1

@[simp]
lemma boundedRatiosEquivReduced_apply {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hX_ne : X.Nonempty) (hX_pos : ∀ p ∈ X, ∀ i j, 0 < p i j)
    (hX_scale : ∀ c : Fin n → ℝ, (∀ i, 0 < c i) → ∀ p ∈ X, scaleMatrix c p ∈ X)
    (α : boundedRatios X) :
    (boundedRatiosEquivReduced hX_ne hX_pos hX_scale α : StrictUpperIndex n → ℝ) =
      offDiagProj α.1 :=
  rfl

@[simp]
lemma boundedRatiosEquivReduced_symm_apply {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hX_ne : X.Nonempty) (hX_pos : ∀ p ∈ X, ∀ i j, 0 < p i j)
    (hX_scale : ∀ c : Fin n → ℝ, (∀ i, 0 < c i) → ∀ p ∈ X, scaleMatrix c p ∈ X)
    (β : reducedBoundedRatios X) :
    ((boundedRatiosEquivReduced hX_ne hX_pos hX_scale).symm β : UpperIndex n → ℝ) =
      liftReducedRatio β.1 :=
  rfl

/-- Equality of optimal bounding constants `f_X(\widetilde{\beta}) = \underline{f}_X(\beta)`
on scaling-stable `X` with positive entries. -/
theorem optimalConst_liftReducedRatio {n : ℕ} {X : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hX_pos : ∀ p ∈ X, ∀ i j, 0 < p i j)
    (hX_scale : ∀ c : Fin n → ℝ, (∀ i, 0 < c i) → ∀ p ∈ X, scaleMatrix c p ∈ X)
    (β : StrictUpperIndex n → ℝ) :
    optimalConst X (liftReducedRatio β) = optimalReducedConst X β := by
  rw [optimalConst_def, optimalReducedConst_def]
  congr 1; ext c
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  exact fun _ ↦ forall_ratioMonomial_liftReducedRatio_le_iff hX_pos hX_scale β c

/-- Equality `f_X(α) = \underline{f}_X(π(α))` for every bounded ratio `α ∈ BR(X)` on a nonempty
scaling-stable set `X` with positive entries. -/
theorem optimalConst_eq_optimalReducedConst_offDiagProj {n : ℕ}
    {X : Set (Matrix (Fin n) (Fin n) ℝ)} (hX_ne : X.Nonempty)
    (hX_pos : ∀ p ∈ X, ∀ i j, 0 < p i j)
    (hX_scale : ∀ c : Fin n → ℝ, (∀ i, 0 < c i) → ∀ p ∈ X, scaleMatrix c p ∈ X)
    {α : UpperIndex n → ℝ} (hα : α ∈ boundedRatios X) :
    optimalConst X α = optimalReducedConst X (offDiagProj α) := by
  conv_lhs =>
    rw [← liftReducedRatio_offDiagProj (balancing_of_mem_boundedRatios hX_ne hX_pos hX_scale hα)]
  exact optimalConst_liftReducedRatio hX_pos hX_scale (offDiagProj α)

/-! ### Clearing Denominators on `𝕃_n` -/

/-- Positive part `max (α e) 0` of an integral exponent vector `α : UpperIndex n → ℤ`. -/
def posPartRatio {n : ℕ} (α : UpperIndex n → ℤ) (e : UpperIndex n) : ℕ :=
  (α e).toNat

/-- Negative part `max (-α e) 0` of an integral exponent vector `α : UpperIndex n → ℤ`. -/
def negPartRatio {n : ℕ} (α : UpperIndex n → ℤ) (e : UpperIndex n) : ℕ :=
  (-α e).toNat

private lemma int_cast_eq_toNat_sub_neg_toNat (z : ℤ) :
    (z : ℝ) = (z.toNat : ℝ) - ((-z).toNat : ℝ) := by
  by_cases hz : 0 ≤ z
  · have h1 : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz
    simp [h1, Int.toNat_of_nonpos (neg_nonpos.mpr hz)]
  · push Not at hz
    have h2 : ((-z).toNat : ℝ) = -(z : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr (le_of_lt hz))
    simp [Int.toNat_of_nonpos (le_of_lt hz), h2]

private lemma ratioMonomial_int_eq_div {n : ℕ} {q : Matrix (Fin n) (Fin n) ℝ}
    (hq : ∀ i j, 0 < q i j) (α : UpperIndex n → ℤ) :
    ratioMonomial q (fun e ↦ (α e : ℝ)) =
      (∏ e : UpperIndex n, (q e.1.1 e.1.2) ^ (posPartRatio α e)) /
        (∏ e : UpperIndex n, (q e.1.1 e.1.2) ^ (negPartRatio α e)) := by
  rw [ratioMonomial_def, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [int_cast_eq_toNat_sub_neg_toNat (α e), Real.rpow_sub (hq e.1.1 e.1.2),
    Real.rpow_natCast, Real.rpow_natCast]
  rfl

private lemma tendsto_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun k ↦ ∏ i ∈ s, f i k) Filter.atTop (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Any integral multiplicative inequality `p^α ≤ c` valid for all `p ∈ 𝕃_n^+` extends by
density of `𝕃_n^+` in `𝕃_n` to every Lorentzian matrix `p ∈ 𝕃_n` in cleared polynomial form. -/
theorem cleared_inequality_of_mem_boundedRatios {n : ℕ}
    (α : UpperIndex n → ℤ) {c : ℝ}
    (hbound : ∀ p ∈ posLorentzianSet n, ratioMonomial p (fun e ↦ (α e : ℝ)) ≤ c)
    {p : Matrix (Fin n) (Fin n) ℝ} (hp : p ∈ lorentzianSet n) :
    ∏ e : UpperIndex n, (p e.1.1 e.1.2) ^ (α e).toNat ≤
      c * ∏ e : UpperIndex n, (p e.1.1 e.1.2) ^ (-α e).toNat := by
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := IsLorentzian.exists_posLorentzian_tendsto hp
  have hk_ineq : ∀ k : ℕ,
      ∏ e : UpperIndex n, (seq k e.1.1 e.1.2) ^ (posPartRatio α e) ≤
        c * ∏ e : UpperIndex n, (seq k e.1.1 e.1.2) ^ (negPartRatio α e) := by
    intro k
    have hpos : ∀ i j, 0 < seq k i j := (hseq_mem k).2
    have hden_pos : 0 < ∏ e : UpperIndex n, (seq k e.1.1 e.1.2) ^ (negPartRatio α e) :=
      Finset.prod_pos fun e _ ↦ pow_pos (hpos e.1.1 e.1.2) _
    have hrat := hbound (seq k) (hseq_mem k)
    rw [ratioMonomial_int_eq_div hpos α, div_le_iff₀ hden_pos] at hrat
    exact hrat
  have hlim_lhs :
      Filter.Tendsto
        (fun k ↦ ∏ e : UpperIndex n, (seq k e.1.1 e.1.2) ^ (posPartRatio α e))
        Filter.atTop
        (nhds (∏ e : UpperIndex n, (p e.1.1 e.1.2) ^ (posPartRatio α e))) :=
    tendsto_finset_prod Finset.univ fun e _ ↦ (hseq_lim e.1.1 e.1.2).pow _
  have hlim_rhs :
      Filter.Tendsto
        (fun k ↦ c * ∏ e : UpperIndex n, (seq k e.1.1 e.1.2) ^ (negPartRatio α e))
        Filter.atTop
        (nhds (c * ∏ e : UpperIndex n, (p e.1.1 e.1.2) ^ (negPartRatio α e))) :=
    (tendsto_finset_prod Finset.univ fun e _ ↦ (hseq_lim e.1.1 e.1.2).pow _).const_mul c
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall hk_ineq)

end Papers.arxiv_2510_25030
