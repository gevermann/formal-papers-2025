module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szil\' ard Gy. R\' ev\' esz, Imre Z. Ruzsa,
   "Densitometria I. Discrete groups", arXiv:2511.18064, https://arxiv.org/abs/2511.18064.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18064.Commarginality
public import Papers.arxiv_2511_18064.MeanEnvelope
public import Papers.arxiv_2511_18064.UppermostMean

/-!
# Absolutely Medial Functions and Means with Prescribed Values

This module formalizes Theorem 5.3, Section 8 ("Means with prescribed values":
Theorem 8.1 `\label{meanextension}`, Remark 8.2, Problem 8.3 necessity, Theorem 8.4
`\label{givenfull}`, Theorem 8.5 `\label{osszeno2}`), and Theorem 4.10 of
Sz. Gy. Révész and I. Z. Ruzsa, *Densitometria I. Discrete groups* (`arXiv:2511.18064v1`,
`banach-ruzsa-v4.tex` lines 538–543, 584–596, and 778–912):

* **Theorem 5.3**:
  * `Papers.arxiv_2511_18064.IsAbsolutelyMedial.isLimitCommarginal_const`,
    `Papers.arxiv_2511_18064.isAbsolutelyMedial_iff_isLimitCommarginal_const`: a bounded function
    is absolutely medial if and only if it is limit-commarginal to a constant.
  * `Papers.arxiv_2511_18064.IsAbsolutelyMedial.upperMean_eq_absoluteMean`,
    `Papers.arxiv_2511_18064.IsAbsolutelyMedial.lowerMean_eq_absoluteMean`,
    `Papers.arxiv_2511_18064.IsAbsolutelyMedial.isMedial`: an absolutely medial function has the
    same mean `absoluteMean f` under all upper and lower means.
* **Section 8 ("Means with prescribed values") and Theorem 4.10**:
  * `Papers.arxiv_2511_18064.SatisfiesPrescribedExtensionCond`: condition `(*)` of Theorem 8.1.
  * `Papers.arxiv_2511_18064.SatisfiesPrescribedExtensionCond.exists_fullMean_extension`:
    **Theorem 8.1** (`\label{meanextension}`, extension of a functional satisfying `(*)` to a full
    mean).
  * `Papers.arxiv_2511_18064.SatisfiesPrescribedExtensionCond.of_isFullMean`,
    `Papers.arxiv_2511_18064.exists_fullMean_extension_iff`: **Remark 8.2** (necessity of `(*)`).
  * `Papers.arxiv_2511_18064.IsUpperMean.sum_le_sum_of_translate_le`: **Problem 8.3**
    (`\label{upperextension}`, necessary condition for extension to an upper mean).
  * `Papers.arxiv_2511_18064.exists_isFullMean_eq`: **Theorem 8.4** (`\label{givenfull}`,
    existence of a full mean `M` with `M f = α` for any `α ∈ [lowestMean f, uppermostMean f]`).
  * `Papers.arxiv_2511_18064.forall_isUpperMean_eq_iff_forall_isFullMean_eq`,
    `Papers.arxiv_2511_18064.forall_isFullMean_eq_iff_isAbsolutelyMedial_sub`,
    `Papers.arxiv_2511_18064`
      `.isAbsolutelyMedial_sub_and_absoluteMean_eq_zero_iff_isLimitCommarginal`,
    `Papers.arxiv_2511_18064.forall_isUpperMean_eq_iff_isLimitCommarginal`,
    `forall_isFullMean_eq_iff_isLimitCommarginal`: **Theorem 8.5** and **Theorem 4.10**.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_18064

open Set Filter
open scoped ENNReal Pointwise Topology lp

variable {G : Type*} [AddCommGroup G]

/-! ### Section 5 (continued): Theorem 5.3 (Absolutely medial functions) -/

/-- Every finite convex combination of translates of `f` is commarginal to `f`
(`banach-ruzsa-v4.tex` line 594). -/
theorem IsConvexTranslateComb.isCommarginal {f g : ℓ^∞(G, ℝ)}
    (h : IsConvexTranslateComb f g) : IsCommarginal g f := by
  obtain ⟨k, c, t, _, hsum, rfl⟩ := isConvexTranslateComb_iff.mp h
  have h1 := IsCommarginal.finset_sum (Finset.univ : Finset (Fin k))
    (fun i _ ↦ (isCommarginal_translate (t i) f).smul (c i))
  rwa [← Finset.sum_smul, hsum, one_smul] at h1

/-- If `f` is limit-commarginal to `const G c`, then `uppermostMean f = c` and `lowestMean f = c`
(`banach-ruzsa-v4.tex` line 588). -/
theorem IsLimitCommarginal.uppermostMean_eq_of_const {f : ℓ^∞(G, ℝ)} {c : ℝ}
    (h : IsLimitCommarginal f (const G c)) : uppermostMean f = c :=
  (h.upperMean_eq isUpperMean_uppermostMean).trans (isUpperMean_uppermostMean.norming c)

theorem IsLimitCommarginal.lowestMean_eq_of_const {f : ℓ^∞(G, ℝ)} {c : ℝ}
    (h : IsLimitCommarginal f (const G c)) : lowestMean f = c :=
  (h.lowerMean_eq isLowerMean_lowestMean).trans (isLowerMean_lowestMean.norming c)

/-- Sufficiency in **Theorem 5.3** (`\label{absolute}`, `banach-ruzsa-v4.tex` line 588):
if `f` is limit-commarginal to `const G c`, then `f` is absolutely medial with
`absoluteMean f = c`. -/
theorem IsLimitCommarginal.isAbsolutelyMedial_of_const {f : ℓ^∞(G, ℝ)} {c : ℝ}
    (h : IsLimitCommarginal f (const G c)) :
    IsAbsolutelyMedial f ∧ absoluteMean f = c := by
  rw [isAbsolutelyMedial_iff, absoluteMean_def]
  exact ⟨h.uppermostMean_eq_of_const.trans h.lowestMean_eq_of_const.symm,
    h.uppermostMean_eq_of_const⟩

/-- Necessity in **Theorem 5.3** (`\label{absolute}`, `banach-ruzsa-v4.tex` lines 588–596):
if `f` is absolutely medial, then `f` is limit-commarginal to `const G (absoluteMean f)`. -/
theorem IsAbsolutelyMedial.isLimitCommarginal_const {f : ℓ^∞(G, ℝ)}
    (hf : IsAbsolutelyMedial f) :
    IsLimitCommarginal f (const G (absoluteMean f)) := by
  set α : ℝ := absoluteMean f
  have hupper : uppermostMean f = α := (absoluteMean_def f).symm
  have hlower : lowestMean f = α := (isAbsolutelyMedial_iff.mp hf).symm.trans hupper
  -- Follow lines 588-595: for each k : ℕ, construct a convex combination h_k of translates of f
  -- with α - 1 / (k + 1) < h_k x < α + 1 / (k + 1) for all x : G.
  have hex : ∀ k : ℕ, ∃ hk : ℓ^∞(G, ℝ),
      IsCommarginal hk f ∧ ‖hk - const G α‖ ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have hε : 0 < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨g, hg, hsup⟩ := exists_isConvexTranslateComb_supVal_lt f hε
    obtain ⟨n, c, t, hc, hsum, rfl⟩ := isConvexTranslateComb_iff.mp hg
    obtain ⟨g', hg', hinf⟩ := exists_isConvexTranslateComb_lt_infVal f hε
    obtain ⟨n', c', t', hc', hsum', rfl⟩ := isConvexTranslateComb_iff.mp hg'
    rw [hupper] at hsup
    rw [hlower] at hinf
    let g₀ : ℓ^∞(G, ℝ) := ∑ i : Fin n, c i • translate (t i) f
    let g₀' : ℓ^∞(G, ℝ) := ∑ j : Fin n', c' j • translate (t' j) f
    let hk : ℓ^∞(G, ℝ) := ∑ i : Fin n, c i • translate (t i) g₀'
    have hcomb_g' : IsConvexTranslateComb g₀' hk :=
      isConvexTranslateComb_iff.mpr ⟨n, c, t, hc, hsum, rfl⟩
    have hcomb_f : IsConvexTranslateComb f hk :=
      IsConvexTranslateComb.trans (isConvexTranslateComb_iff.mpr ⟨n', c', t', hc', hsum', rfl⟩)
        hcomb_g'
    have hcomb_g : IsConvexTranslateComb g₀ hk := by
      rw [isConvexTranslateComb_iff]
      refine ⟨n', c', t', hc', hsum', ?_⟩
      dsimp [hk, g₀, g₀']
      simp_rw [translate_finset_sum, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [translate_smul, translate_smul, translate_translate, translate_translate,
        smul_comm, add_comm (t i) (t' j)]
    refine ⟨hk, hcomb_f.isCommarginal, lp.norm_le_of_forall_le hε.le fun x ↦ ?_⟩
    rw [lp.coeFn_sub, Pi.sub_apply, const_apply, Real.norm_eq_abs, abs_sub_le_iff]
    have hle_sup : hk x ≤ supVal g₀ := hcomb_g.le_supVal x
    have hinf_le : infVal g₀' ≤ hk x := hcomb_g'.infVal_le x
    constructor <;> linarith
  let hk : ℕ → ℓ^∞(G, ℝ) := fun k ↦ Classical.choose (hex k)
  have hhk_comm : ∀ k : ℕ, IsCommarginal (hk k) f := fun k ↦ (Classical.choose_spec (hex k)).1
  have hhk_norm : ∀ k : ℕ, ‖hk k - const G α‖ ≤ 1 / ((k : ℝ) + 1) :=
    fun k ↦ (Classical.choose_spec (hex k)).2
  rw [isLimitCommarginal_iff_exists_isCommarginal_tendsto]
  refine ⟨hk, hhk_comm, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun k ↦ norm_nonneg (hk k - const G α)) hhk_norm
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- **Theorem 5.3** (`\label{absolute}`, `banach-ruzsa-v4.tex` lines 584–596):
A bounded function `f : ℓ^∞(G, ℝ)` is absolutely medial if and only if it is limit-commarginal to
a constant. -/
theorem isAbsolutelyMedial_iff_isLimitCommarginal_const (f : ℓ^∞(G, ℝ)) :
    IsAbsolutelyMedial f ↔ ∃ c : ℝ, IsLimitCommarginal f (const G c) := by
  constructor
  · intro hf
    exact ⟨absoluteMean f, hf.isLimitCommarginal_const⟩
  · rintro ⟨c, hc⟩
    exact hc.isAbsolutelyMedial_of_const.1

/-- An absolutely medial function has upper mean equal to `absoluteMean f` under every upper mean
`Mbar` (`banach-ruzsa-v4.tex` lines 581–582). -/
theorem IsAbsolutelyMedial.upperMean_eq_absoluteMean {f : ℓ^∞(G, ℝ)} (hf : IsAbsolutelyMedial f)
    {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar) :
    Mbar f = absoluteMean f :=
  (hf.isLimitCommarginal_const.upperMean_eq hM).trans (hM.norming (absoluteMean f))

/-- An absolutely medial function has lower mean equal to `absoluteMean f` under every lower mean
`Munder` (`banach-ruzsa-v4.tex` lines 581–582). -/
theorem IsAbsolutelyMedial.lowerMean_eq_absoluteMean {f : ℓ^∞(G, ℝ)} (hf : IsAbsolutelyMedial f)
    {Munder : ℓ^∞(G, ℝ) → ℝ} (hM : IsLowerMean Munder) :
    Munder f = absoluteMean f :=
  (hf.isLimitCommarginal_const.lowerMean_eq hM).trans (hM.norming (absoluteMean f))

/-- An absolutely medial function is medial with respect to every upper mean `Mbar`
(`banach-ruzsa-v4.tex` lines 581–582). -/
theorem IsAbsolutelyMedial.isMedial {f : ℓ^∞(G, ℝ)} (hf : IsAbsolutelyMedial f)
    {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar) :
    IsMedial Mbar f := by
  rw [isMedial_iff, hf.upperMean_eq_absoluteMean hM,
    hf.lowerMean_eq_absoluteMean hM.isLowerMean_conjugate]

/-! ### Section 8: Means with prescribed values (Theorem 8.1, Remark 8.2, Problem 8.3) -/

/-- Condition `(*)` of **Theorem 8.1** (`\label{meanextension}`, `banach-ruzsa-v4.tex`
lines 781–790): constants belong to `Λ` with `μ (const G c) = c`, and for every finite linear
combination of translates of elements of `Λ`, if `∑ i : Fin k, c i * f i (x + t i) ≥ 0` for all
`x : G`, then `∑ i : Fin k, c i * μ (f i) ≥ 0`. -/
structure SatisfiesPrescribedExtensionCond (Λ : Set ℓ^∞(G, ℝ)) (μ : ℓ^∞(G, ℝ) → ℝ) : Prop where
  const_mem : ∀ c : ℝ, const G c ∈ Λ
  map_const : ∀ c : ℝ, μ (const G c) = c
  nonneg_of_sum_translate_nonneg :
    ∀ (k : ℕ) (f : Fin k → ℓ^∞(G, ℝ)) (t : Fin k → G) (c : Fin k → ℝ),
      (∀ i, f i ∈ Λ) →
      (∀ x : G, 0 ≤ ∑ i, c i * f i (x + t i)) →
      0 ≤ ∑ i, c i * μ (f i)

namespace SatisfiesPrescribedExtensionCond

variable {Λ : Set ℓ^∞(G, ℝ)} {μ : ℓ^∞(G, ℝ) → ℝ} (h : SatisfiesPrescribedExtensionCond Λ μ)

include h

/-- Finite-index version of condition `(*)` indexed by any `[Fintype ι]`. -/
theorem nonneg_of_fintype_sum_translate_nonneg {ι : Type*} [Fintype ι]
    (f : ι → ℓ^∞(G, ℝ)) (t : ι → G) (c : ι → ℝ)
    (hf : ∀ i, f i ∈ Λ) (hnonneg : ∀ x : G, 0 ≤ ∑ i, c i * f i (x + t i)) :
    0 ≤ ∑ i, c i * μ (f i) := by
  classical
  let e := Fintype.equivFin ι
  have h1 := h.nonneg_of_sum_translate_nonneg (Fintype.card ι)
    (fun i ↦ f (e.symm i)) (fun i ↦ t (e.symm i)) (fun i ↦ c (e.symm i))
    (fun i ↦ hf (e.symm i)) fun x ↦ by
      rw [e.symm.sum_comp (fun i ↦ c i * f i (x + t i))]
      exact hnonneg x
  rwa [e.symm.sum_comp (fun i ↦ c i * μ (f i))] at h1

/-- Key upper-bound lemma from the proof of **Theorem 8.1** (`banach-ruzsa-v4.tex` lines 845–853):
under condition `(*)`, for any finite linear combination `w = ∑ i, c i • translate (t i) (f i)` of
translates of elements `f i ∈ Λ`, the prescribed value `∑ i, c i * μ (f i)` is bounded above by
`uppermostMean w`. -/
theorem sum_le_uppermostMean {ι : Type*} [Fintype ι]
    (f : ι → ℓ^∞(G, ℝ)) (t : ι → G) (c : ι → ℝ) (hf : ∀ i, f i ∈ Λ) :
    (∑ i, c i * μ (f i)) ≤ uppermostMean (∑ i, c i • translate (t i) (f i)) := by
  classical
  let w : ℓ^∞(G, ℝ) := ∑ i, c i • translate (t i) (f i)
  set α : ℝ := uppermostMean w
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨g, hg, hsup⟩ := exists_isConvexTranslateComb_supVal_lt w hε
  obtain ⟨m, a, u, _, hsum_a, rfl⟩ := isConvexTranslateComb_iff.mp hg
  let F : Option (Fin m × ι) → ℓ^∞(G, ℝ) := fun q ↦
    match q with
    | none => const G (α + ε)
    | some p => f p.2
  let T : Option (Fin m × ι) → G := fun q ↦
    match q with
    | none => 0
    | some p => u p.1 + t p.2
  let C : Option (Fin m × ι) → ℝ := fun q ↦
    match q with
    | none => 1
    | some p => -(a p.1 * c p.2)
  have hF_mem : ∀ q : Option (Fin m × ι), F q ∈ Λ := by
    rintro (_ | ⟨j, i⟩)
    · exact h.const_mem (α + ε)
    · exact hf i
  have hpt : ∀ x : G, 0 ≤ ∑ q : Option (Fin m × ι), C q * F q (x + T q) := by
    intro x
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    dsimp [C, F, T]
    have hgx : (∑ j : Fin m, a j • translate (u j) w) x =
        ∑ j : Fin m, ∑ i : ι, a j * c i * f i (x + (u j + t i)) := by
      simp only [w, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        translate_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [add_assoc]
      ring
    have hneg : (∑ j : Fin m, ∑ i : ι, -(a j * c i) * f i (x + (u j + t i))) =
        -((∑ j : Fin m, a j • translate (u j) w) x) := by
      rw [hgx, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hneg, one_mul, const_apply]
    have hle : (∑ j : Fin m, a j • translate (u j) w) x ≤ α + ε :=
      (le_supVal _ x).trans hsup.le
    linarith
  have hμ_nonneg := h.nonneg_of_fintype_sum_translate_nonneg F T C hF_mem hpt
  rw [Fintype.sum_option, Fintype.sum_prod_type] at hμ_nonneg
  dsimp [C, F] at hμ_nonneg
  rw [h.map_const (α + ε), one_mul] at hμ_nonneg
  have hμ_sum : (∑ j : Fin m, ∑ i : ι, -(a j * c i) * μ (f i)) =
      -(∑ i : ι, c i * μ (f i)) := by
    have h1 : ∀ j : Fin m,
        (∑ i : ι, -(a j * c i) * μ (f i)) = -a j * (∑ i : ι, c i * μ (f i)) := fun j ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp_rw [h1, ← Finset.sum_mul, Finset.sum_neg_distrib, hsum_a, neg_one_mul]
  linarith

private theorem sum_le_of_sum_translate_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f₁ : ι₁ → ℓ^∞(G, ℝ)) (t₁ : ι₁ → G) (c₁ : ι₁ → ℝ) (hf₁ : ∀ i, f₁ i ∈ Λ)
    (f₂ : ι₂ → ℓ^∞(G, ℝ)) (t₂ : ι₂ → G) (c₂ : ι₂ → ℝ) (hf₂ : ∀ j, f₂ j ∈ Λ)
    (heq : (∑ i, c₁ i • translate (t₁ i) (f₁ i)) = ∑ j, c₂ j • translate (t₂ j) (f₂ j)) :
    (∑ i, c₁ i * μ (f₁ i)) ≤ ∑ j, c₂ j * μ (f₂ j) := by
  have hbound := h.sum_le_uppermostMean (Sum.elim f₁ f₂) (Sum.elim t₁ t₂)
    (Sum.elim c₁ (-c₂)) (Sum.rec hf₁ hf₂)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hbound
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib,
    neg_mul] at hbound
  have hzero : (∑ x : ι₁, c₁ x • translate (t₁ x) (f₁ x)) +
      -(∑ x : ι₂, c₂ x • translate (t₂ x) (f₂ x)) = 0 := by
    rw [heq, add_neg_cancel]
  rw [hzero, isUpperMean_uppermostMean.map_zero] at hbound
  linarith

/-- Well-definedness of the linear extension in **Theorem 8.1** (`banach-ruzsa-v4.tex`
lines 809–813): if two finite linear combinations of translates of elements of `Λ` are equal in
`ℓ^∞(G, ℝ)`, then their prescribed linear combinations of `μ`-values are equal. -/
theorem sum_eq_of_sum_translate_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f₁ : ι₁ → ℓ^∞(G, ℝ)) (t₁ : ι₁ → G) (c₁ : ι₁ → ℝ) (hf₁ : ∀ i, f₁ i ∈ Λ)
    (f₂ : ι₂ → ℓ^∞(G, ℝ)) (t₂ : ι₂ → G) (c₂ : ι₂ → ℝ) (hf₂ : ∀ j, f₂ j ∈ Λ)
    (heq : (∑ i, c₁ i • translate (t₁ i) (f₁ i)) = ∑ j, c₂ j • translate (t₂ j) (f₂ j)) :
    (∑ i, c₁ i * μ (f₁ i)) = ∑ j, c₂ j * μ (f₂ j) :=
  le_antisymm (h.sum_le_of_sum_translate_eq f₁ t₁ c₁ hf₁ f₂ t₂ c₂ hf₂ heq)
    (h.sum_le_of_sum_translate_eq f₂ t₂ c₂ hf₂ f₁ t₁ c₁ hf₁ heq.symm)

omit h in
/-- The linear subspace of `ℓ^∞(G, ℝ)` generated by all translates of elements of `Λ`
(`banach-ruzsa-v4.tex` lines 804–808). -/
private def prescribedSubmodule (Λ : Set ℓ^∞(G, ℝ)) : Submodule ℝ ℓ^∞(G, ℝ) where
  carrier := {w : ℓ^∞(G, ℝ) | ∃ (k : ℕ) (f : Fin k → ℓ^∞(G, ℝ)) (t : Fin k → G) (c : Fin k → ℝ),
    (∀ i, f i ∈ Λ) ∧ w = ∑ i, c i • translate (t i) (f i)}
  zero_mem' := ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩
  add_mem' := by
    rintro w₁ w₂ ⟨k₁, f₁, t₁, c₁, hf₁, rfl⟩ ⟨k₂, f₂, t₂, c₂, hf₂, rfl⟩
    classical
    let e := Fintype.equivFin (Fin k₁ ⊕ Fin k₂)
    refine ⟨Fintype.card (Fin k₁ ⊕ Fin k₂),
      fun i ↦ Sum.elim f₁ f₂ (e.symm i),
      fun i ↦ Sum.elim t₁ t₂ (e.symm i),
      fun i ↦ Sum.elim c₁ c₂ (e.symm i),
      fun i ↦ ?_, ?_⟩
    · dsimp only
      rcases e.symm i with j | j
      · exact hf₁ j
      · exact hf₂ j
    · rw [← e.sum_comp (fun i ↦ Sum.elim c₁ c₂ (e.symm i) •
          translate (Sum.elim t₁ t₂ (e.symm i)) (Sum.elim f₁ f₂ (e.symm i)))]
      simp only [Equiv.symm_apply_apply]
      rw [Fintype.sum_sum_type]
      rfl
  smul_mem' := by
    rintro a w ⟨k, f, t, c, hf, rfl⟩
    refine ⟨k, f, t, fun i ↦ a * c i, hf, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]

omit h in
private theorem mem_prescribedSubmodule_of_mem {f : ℓ^∞(G, ℝ)} (hf : f ∈ Λ) :
    f ∈ prescribedSubmodule Λ :=
  ⟨1, fun _ ↦ f, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ hf, by simp⟩

/-- The well-defined linear functional `M₀(∑ c_i translate (t_i) f_i) = ∑ c_i μ(f_i)` on
`prescribedSubmodule Λ` (`banach-ruzsa-v4.tex` lines 807–813). -/
private def prescribedLinearMap : prescribedSubmodule Λ →ₗ[ℝ] ℝ where
  toFun w :=
    let k := Classical.choose w.2
    let f := Classical.choose (Classical.choose_spec w.2)
    let t := Classical.choose (Classical.choose_spec (Classical.choose_spec w.2))
    let c := Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec w.2)))
    ∑ i : Fin k, c i * μ (f i)
  map_add' w₁ w₂ := by
    let k₁ := Classical.choose w₁.2
    let f₁ := Classical.choose (Classical.choose_spec w₁.2)
    let t₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec w₁.2))
    let c₁ := Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec w₁.2)))
    have hw₁ : (∀ i, f₁ i ∈ Λ) ∧ w₁.1 = ∑ i : Fin k₁, c₁ i • translate (t₁ i) (f₁ i) :=
      Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec w₁.2)))
    let k₂ := Classical.choose w₂.2
    let f₂ := Classical.choose (Classical.choose_spec w₂.2)
    let t₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec w₂.2))
    let c₂ := Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec w₂.2)))
    have hw₂ : (∀ i, f₂ i ∈ Λ) ∧ w₂.1 = ∑ i : Fin k₂, c₂ i • translate (t₂ i) (f₂ i) :=
      Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec w₂.2)))
    let k := Classical.choose (w₁ + w₂).2
    let f := Classical.choose (Classical.choose_spec (w₁ + w₂).2)
    let t := Classical.choose (Classical.choose_spec (Classical.choose_spec (w₁ + w₂).2))
    let c := Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (w₁ + w₂).2)))
    have hw : (∀ i, f i ∈ Λ) ∧ (w₁ + w₂).1 = ∑ i : Fin k, c i • translate (t i) (f i) :=
      Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (w₁ + w₂).2)))
    have heq := h.sum_eq_of_sum_translate_eq f t c hw.1
      (Sum.elim f₁ f₂) (Sum.elim t₁ t₂) (Sum.elim c₁ c₂) (Sum.rec hw₁.1 hw₂.1)
      (by
        rw [Fintype.sum_sum_type]
        exact hw.2.symm.trans (congr_arg₂ (· + ·) hw₁.2 hw₂.2))
    rw [Fintype.sum_sum_type] at heq
    exact heq
  map_smul' a w := by
    let k₁ := Classical.choose w.2
    let f₁ := Classical.choose (Classical.choose_spec w.2)
    let t₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec w.2))
    let c₁ := Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec w.2)))
    have hw₁ : (∀ i, f₁ i ∈ Λ) ∧ w.1 = ∑ i : Fin k₁, c₁ i • translate (t₁ i) (f₁ i) :=
      Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec w.2)))
    let k := Classical.choose (a • w).2
    let f := Classical.choose (Classical.choose_spec (a • w).2)
    let t := Classical.choose (Classical.choose_spec (Classical.choose_spec (a • w).2))
    let c := Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (a • w).2)))
    have hw : (∀ i, f i ∈ Λ) ∧ (a • w).1 = ∑ i : Fin k, c i • translate (t i) (f i) :=
      Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (a • w).2)))
    have heq := h.sum_eq_of_sum_translate_eq f t c hw.1
      f₁ t₁ (fun i ↦ a * c₁ i) hw₁.1
      (by
        refine hw.2.symm.trans ((congr_arg (a • ·) hw₁.2).trans ?_)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul])
    change (∑ i : Fin k, c i * μ (f i)) = a * ∑ i : Fin k₁, c₁ i * μ (f₁ i)
    rw [heq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

private theorem prescribedLinearMap_le_uppermostMean (w : prescribedSubmodule Λ) :
    h.prescribedLinearMap w ≤ uppermostMean w.1 := by
  let k := Classical.choose w.2
  let f := Classical.choose (Classical.choose_spec w.2)
  let t := Classical.choose (Classical.choose_spec (Classical.choose_spec w.2))
  let c := Classical.choose
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec w.2)))
  have hw : (∀ i, f i ∈ Λ) ∧ w.1 = ∑ i : Fin k, c i • translate (t i) (f i) :=
    Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec w.2)))
  change (∑ i : Fin k, c i * μ (f i)) ≤ uppermostMean w.1
  rw [hw.2]
  exact h.sum_le_uppermostMean f t c hw.1

private theorem prescribedLinearMap_eq_of_mem {f : ℓ^∞(G, ℝ)} (hf : f ∈ Λ) :
    h.prescribedLinearMap ⟨f, mem_prescribedSubmodule_of_mem hf⟩ = μ f := by
  let w : prescribedSubmodule Λ := ⟨f, mem_prescribedSubmodule_of_mem hf⟩
  let k := Classical.choose w.2
  let fn := Classical.choose (Classical.choose_spec w.2)
  let t := Classical.choose (Classical.choose_spec (Classical.choose_spec w.2))
  let c := Classical.choose
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec w.2)))
  have hw : (∀ i, fn i ∈ Λ) ∧ w.1 = ∑ i : Fin k, c i • translate (t i) (fn i) :=
    Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec w.2)))
  have heq := h.sum_eq_of_sum_translate_eq fn t c hw.1
    (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1) (fun _ ↦ hf)
    (by
      have h1 : (∑ _i : Fin 1, (1 : ℝ) • translate (0 : G) f) = f := by simp
      exact hw.2.symm.trans h1.symm)
  change (∑ i : Fin k, c i * μ (fn i)) = μ f
  simpa using heq

/-- **Theorem 8.1** (`\label{meanextension}`, `banach-ruzsa-v4.tex` lines 781–855):
If a functional `μ` on a subset `Λ ⊆ ℓ^∞(G, ℝ)` satisfies condition `(*)`, then `μ` can be
extended to a full mean `M : ℓ^∞(G, ℝ) → ℝ`. -/
theorem exists_fullMean_extension :
    ∃ M : ℓ^∞(G, ℝ) → ℝ, IsFullMean M ∧ ∀ f ∈ Λ, M f = μ f := by
  let p : ℓ^∞(G, ℝ) →ₗ.[ℝ] ℝ := ⟨prescribedSubmodule Λ, h.prescribedLinearMap⟩
  obtain ⟨M, hM_ext, hM_le⟩ := exists_extension_of_le_sublinear p uppermostMean
    (fun c hc x ↦ isUpperMean_uppermostMean.homog c x hc.le)
    isUpperMean_uppermostMean.subadd h.prescribedLinearMap_le_uppermostMean
  refine ⟨M, (isUpperMean_uppermostMean.isFullMean_of_linearMap_le M hM_le).1, fun f hf ↦ ?_⟩
  have h1 := hM_ext ⟨f, mem_prescribedSubmodule_of_mem hf⟩
  exact h1.trans (h.prescribedLinearMap_eq_of_mem hf)

end SatisfiesPrescribedExtensionCond

/-- **Remark 8.2** (`banach-ruzsa-v4.tex` lines 792–797):
Condition `(*)` is necessary for the existence of a full mean extending `μ`. -/
theorem SatisfiesPrescribedExtensionCond.of_isFullMean {Λ : Set ℓ^∞(G, ℝ)}
    {μ M : ℓ^∞(G, ℝ) → ℝ} (hM : IsFullMean M)
    (hconst : ∀ c : ℝ, const G c ∈ Λ) (hext : ∀ f ∈ Λ, M f = μ f) :
    SatisfiesPrescribedExtensionCond Λ μ where
  const_mem := hconst
  map_const := fun c ↦ (hext (const G c) (hconst c)).symm.trans (hM.isUpperMean.norming c)
  nonneg_of_sum_translate_nonneg := fun k f t c hf hnonneg ↦ by
    let g : ℓ^∞(G, ℝ) := ∑ i : Fin k, c i • translate (t i) (f i)
    have hg_nonneg : ∀ x : G, 0 ≤ g x := fun x ↦ by
      simp only [g, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        translate_apply]
      exact hnonneg x
    have hMg_nonneg : 0 ≤ M g := hM.isUpperMean.nonneg_of_nonneg hg_nonneg
    have hMg_eq : M g = ∑ i : Fin k, c i * μ (f i) := by
      rw [← hM.toLinearMap_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hM.toLinearMap.map_smul, smul_eq_mul, hM.toLinearMap_apply,
        hM.isUpperMean.map_translate (t i) (f i), hext (f i) (hf i)]
    rwa [hMg_eq] at hMg_nonneg

/-- **Theorem 8.1 and Remark 8.2 combined** (`\label{meanextension}`, `banach-ruzsa-v4.tex`
lines 781–797): when `Λ` contains all constant functions, `μ` extends to a full mean if and only if
`SatisfiesPrescribedExtensionCond Λ μ` holds. -/
theorem exists_fullMean_extension_iff {Λ : Set ℓ^∞(G, ℝ)} {μ : ℓ^∞(G, ℝ) → ℝ}
    (hconst : ∀ c : ℝ, const G c ∈ Λ) :
    (∃ M : ℓ^∞(G, ℝ) → ℝ, IsFullMean M ∧ ∀ f ∈ Λ, M f = μ f) ↔
      SatisfiesPrescribedExtensionCond Λ μ :=
  ⟨fun ⟨_, hM, hext⟩ ↦ SatisfiesPrescribedExtensionCond.of_isFullMean hM hconst hext,
   SatisfiesPrescribedExtensionCond.exists_fullMean_extension⟩

/-- **Problem 8.3 necessity** (`\label{upperextension}`, `banach-ruzsa-v4.tex` lines 857–866):
For any upper mean `Mbar`, if `c_1, \ldots, c_k > 0`, `d_1, \ldots, d_m > 0`, and
`∑_{j=1}^m d_j g(x + u_j) ≤ ∑_{i=1}^k c_i f_i(x + t_i)` for all `x : G`, then
`(∑_{j=1}^m d_j) Mbar(g) ≤ ∑_{i=1}^k c_i Mbar(f_i)`. -/
theorem IsUpperMean.sum_le_sum_of_translate_le {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar)
    {k m : ℕ} (f : Fin k → ℓ^∞(G, ℝ)) (g : ℓ^∞(G, ℝ))
    (t : Fin k → G) (u : Fin m → G) (c : Fin k → ℝ) (d : Fin m → ℝ)
    (hc : ∀ i, 0 < c i) (hd : ∀ j, 0 < d j)
    (hle : ∀ x : G, (∑ j : Fin m, d j * g (x + u j)) ≤ ∑ i : Fin k, c i * f i (x + t i)) :
    (∑ j : Fin m, d j) * Mbar g ≤ ∑ i : Fin k, c i * Mbar (f i) := by
  let lhs : ℓ^∞(G, ℝ) := ∑ j : Fin m, d j • translate (u j) g
  let rhs : ℓ^∞(G, ℝ) := ∑ i : Fin k, c i • translate (t i) (f i)
  have hM_lhs : Mbar lhs = (∑ j : Fin m, d j) * Mbar g :=
    hM.general_restricted_additivity_finset Finset.univ d u g
      (Finset.sum_nonneg fun j _ ↦ (hd j).le)
  have hM_le : Mbar lhs ≤ Mbar rhs := hM.mono fun x ↦ by
    simp only [lhs, rhs, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      translate_apply]
    exact hle x
  have hM_rhs : ∀ s : Finset (Fin k),
      Mbar (∑ i ∈ s, c i • translate (t i) (f i)) ≤ ∑ i ∈ s, c i * Mbar (f i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [hM.map_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      calc
        Mbar (c a • translate (t a) (f a) + ∑ i ∈ s, c i • translate (t i) (f i))
            ≤ Mbar (c a • translate (t a) (f a)) +
              Mbar (∑ i ∈ s, c i • translate (t i) (f i)) := hM.subadd _ _
        _ = c a * Mbar (f a) + Mbar (∑ i ∈ s, c i • translate (t i) (f i)) := by
          rw [hM.homog (c a) _ (hc a).le, hM.map_translate (t a) (f a)]
        _ ≤ c a * Mbar (f a) + ∑ i ∈ s, c i * Mbar (f i) := add_le_add_right ih _
  exact (hM_lhs.symm.le.trans hM_le).trans (hM_rhs Finset.univ)

/-! ### Theorem 8.4: Full mean taking any value in `[lowestMean f, uppermostMean f]` -/

/-- For any finite linear combination of translates of `f`, if `lowestMean f ≤ α ≤ uppermostMean f`,
then `lowestMean (∑ i, c i • translate (t i) f) ≤ (∑ i, c i) * α`
(`banach-ruzsa-v4.tex` lines 876–882). -/
private theorem lowestMean_sum_translate_le {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (t : ι → G) (f : ℓ^∞(G, ℝ)) {α : ℝ}
    (h₁ : lowestMean f ≤ α) (h₂ : α ≤ uppermostMean f) :
    lowestMean (∑ i ∈ s, c i • translate (t i) f) ≤ (∑ i ∈ s, c i) * α := by
  rw [lowestMean_apply]
  rcases le_total 0 (∑ i ∈ s, c i) with hsum | hsum
  · have hneg : -(∑ i ∈ s, c i • translate (t i) f) = ∑ i ∈ s, c i • translate (t i) (-f) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← smul_neg, ← translate_neg]
    rw [hneg, isUpperMean_uppermostMean.general_restricted_additivity_finset s c t (-f) hsum]
    have hlow : -(uppermostMean (-f)) = lowestMean f := (lowestMean_apply f).symm
    calc
      -((∑ i ∈ s, c i) * uppermostMean (-f))
          = (∑ i ∈ s, c i) * lowestMean f := by rw [← hlow]; ring
      _ ≤ (∑ i ∈ s, c i) * α := mul_le_mul_of_nonneg_left h₁ hsum
  · have hneg : -(∑ i ∈ s, c i • translate (t i) f) =
        ∑ i ∈ s, (-c i) • translate (t i) f := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ (neg_smul (c i) _).symm
    have hsum_neg : 0 ≤ ∑ i ∈ s, -c i := by
      rw [Finset.sum_neg_distrib]
      linarith
    rw [hneg,
      isUpperMean_uppermostMean.general_restricted_additivity_finset s (fun i ↦ -c i) t f hsum_neg,
      Finset.sum_neg_distrib]
    calc
      -(-(∑ i ∈ s, c i) * uppermostMean f)
          = (∑ i ∈ s, c i) * uppermostMean f := by ring
      _ ≤ (∑ i ∈ s, c i) * α := mul_le_mul_of_nonpos_left h₂ hsum

/-- **Theorem 8.4** (`\label{givenfull}`, `banach-ruzsa-v4.tex` lines 868–883):
Let `f : ℓ^∞(G, ℝ)` be a bounded function and `α ∈ [lowestMean f, uppermostMean f]`. Then there is
a full mean `M` such that `M f = α`. -/
theorem exists_isFullMean_eq (f : ℓ^∞(G, ℝ)) {α : ℝ}
    (h₁ : lowestMean f ≤ α) (h₂ : α ≤ uppermostMean f) :
    ∃ M : ℓ^∞(G, ℝ) → ℝ, IsFullMean M ∧ M f = α := by
  classical
  -- Follow lines 873-883: apply Theorem 8.1 to Λ = insert f (range (const G)).
  let Λ : Set ℓ^∞(G, ℝ) := insert f (range (const G))
  let μ : ℓ^∞(G, ℝ) → ℝ := fun g ↦ if g = f then α else g 0
  have hμ_const : ∀ c : ℝ, μ (const G c) = c := by
    intro c
    dsimp [μ]
    split_ifs with hcf
    · subst hcf
      have hlow : lowestMean (const G c) = c := isLowerMean_lowestMean.norming c
      have hup : uppermostMean (const G c) = c := isUpperMean_uppermostMean.norming c
      linarith
    · exact const_apply c 0
  have hcond : SatisfiesPrescribedExtensionCond Λ μ := by
    refine
      { const_mem := fun c ↦ Or.inr ⟨c, rfl⟩
        map_const := hμ_const
        nonneg_of_sum_translate_nonneg := fun k fn t c hfn hnonneg ↦ ?_ }
    let s : Finset (Fin k) := Finset.univ.filter fun i ↦ fn i = f
    let sc : Finset (Fin k) := Finset.univ.filter fun i ↦ fn i ≠ f
    have hconst_i : ∀ i ∈ sc, fn i = const G (μ (fn i)) := by
      intro i hi
      have hne : fn i ≠ f := (Finset.mem_filter.mp hi).2
      rcases hfn i with hfi | ⟨d, hd⟩
      · exact (hne hfi).elim
      · rw [← hd, hμ_const d]
    let C : ℝ := ∑ i ∈ sc, c i * μ (fn i)
    have hfun_le : ∀ x : G,
        0 ≤ ((∑ i ∈ s, c i • translate (t i) f) + const G C) x := by
      intro x
      rw [lp.coeFn_add, Pi.add_apply, const_apply, lp.coeFn_sum, Finset.sum_apply]
      have hsplit : (∑ i : Fin k, c i * fn i (x + t i)) =
          (∑ i ∈ s, c i * fn i (x + t i)) + ∑ i ∈ sc, c i * fn i (x + t i) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ fn i = f)
          (fun i ↦ c i * fn i (x + t i))).symm
      have hs_eq : (∑ i ∈ s, (c i • translate (t i) f) x) =
          ∑ i ∈ s, c i * fn i (x + t i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.mp hi).2, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          translate_apply]
      have hsc_eq : C = ∑ i ∈ sc, c i * fn i (x + t i) := by
        dsimp only [C]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        conv_rhs => rw [hconst_i i hi, const_apply]
      rw [hs_eq, hsc_eq, ← hsplit]
      exact hnonneg x
    have hlow_nonneg : 0 ≤ lowestMean ((∑ i ∈ s, c i • translate (t i) f) + const G C) := by
      rw [← (isLowerMean_lowestMean (G := G)).norming 0, const_zero]
      exact isLowerMean_lowestMean.mono hfun_le
    rw [lowestMean_add_const] at hlow_nonneg
    have hlow_le := lowestMean_sum_translate_le s c t f h₁ h₂
    have hμ_split : (∑ i : Fin k, c i * μ (fn i)) = (∑ i ∈ s, c i) * α + C := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ fn i = f)
        (fun i ↦ c i * μ (fn i))]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hfi : fn i = f := (Finset.mem_filter.mp hi).2
      have hμf : μ (fn i) = α := by simp [μ, hfi]
      rw [hμf]
    linarith
  obtain ⟨M, hM, hext⟩ := hcond.exists_fullMean_extension
  refine ⟨M, hM, ?_⟩
  have hMf := hext f (Or.inl rfl)
  simpa [μ] using hMf

/-! ### Theorem 8.5 and Theorem 4.10: Equivalence of mean equality and limit-commarginality -/

/-- Equivalence `(a) ↔ (b)` of **Theorem 8.5** (`\label{osszeno2}`, `banach-ruzsa-v4.tex`
lines 890–893 and 901–910): equality under all upper means is equivalent to equality under all full
means. -/
theorem forall_isUpperMean_eq_iff_forall_isFullMean_eq (f g : ℓ^∞(G, ℝ)) :
    (∀ Mbar : ℓ^∞(G, ℝ) → ℝ, IsUpperMean Mbar → Mbar f = Mbar g) ↔
      (∀ M : ℓ^∞(G, ℝ) → ℝ, IsFullMean M → M f = M g) := by
  constructor
  · intro h M hM
    exact h M hM.isUpperMean
  · intro h Mbar hMbar
    have hzero : ∀ α : ℝ, lowestMean (f - g) ≤ α → α ≤ uppermostMean (f - g) → α = 0 := by
      intro α h₁ h₂
      obtain ⟨M, hM, hMfg⟩ := exists_isFullMean_eq (f - g) h₁ h₂
      rw [hM.map_sub, h M hM, sub_self] at hMfg
      exact hMfg.symm
    have hle := lowestMean_le_uppermostMean (f - g)
    have hlow0 : lowestMean (f - g) = 0 := hzero _ le_rfl hle
    have hup0 : uppermostMean (f - g) = 0 := hzero _ hle le_rfl
    have hup_gf0 : uppermostMean (g - f) = 0 := by
      have heq : g - f = -(f - g) := (neg_sub f g).symm
      rw [heq]
      linarith [lowestMean_apply (f - g)]
    apply le_antisymm
    · calc
        Mbar f = Mbar (g + (f - g)) := by rw [add_sub_cancel]
        _ ≤ Mbar g + Mbar (f - g) := hMbar.subadd g (f - g)
        _ ≤ Mbar g + uppermostMean (f - g) := add_le_add_right (hMbar.le_uppermostMean (f - g)) _
        _ = Mbar g := by rw [hup0, add_zero]
    · calc
        Mbar g = Mbar (f + (g - f)) := by rw [add_sub_cancel]
        _ ≤ Mbar f + Mbar (g - f) := hMbar.subadd f (g - f)
        _ ≤ Mbar f + uppermostMean (g - f) := add_le_add_right (hMbar.le_uppermostMean (g - f)) _
        _ = Mbar f := by rw [hup_gf0, add_zero]

/-- Equivalence `(b) ↔ (c)` of **Theorem 8.5** (`\label{osszeno2}`, `banach-ruzsa-v4.tex`
lines 892–895 and 907–910): `M f = M g` for every full mean `M` if and only if `f - g` is
absolutely medial with `absoluteMean (f - g) = 0`. -/
theorem forall_isFullMean_eq_iff_isAbsolutelyMedial_sub (f g : ℓ^∞(G, ℝ)) :
    (∀ M : ℓ^∞(G, ℝ) → ℝ, IsFullMean M → M f = M g) ↔
      (IsAbsolutelyMedial (f - g) ∧ absoluteMean (f - g) = 0) := by
  constructor
  · intro h
    have hzero : ∀ α : ℝ, lowestMean (f - g) ≤ α → α ≤ uppermostMean (f - g) → α = 0 := by
      intro α h₁ h₂
      obtain ⟨M, hM, hMfg⟩ := exists_isFullMean_eq (f - g) h₁ h₂
      rw [hM.map_sub, h M hM, sub_self] at hMfg
      exact hMfg.symm
    have hle := lowestMean_le_uppermostMean (f - g)
    have hlow0 : lowestMean (f - g) = 0 := hzero _ le_rfl hle
    have hup0 : uppermostMean (f - g) = 0 := hzero _ hle le_rfl
    rw [isAbsolutelyMedial_iff, absoluteMean_def]
    exact ⟨hup0.trans hlow0.symm, hup0⟩
  · rintro ⟨habs, hmean0⟩ M hM
    have hsub : M (f - g) = 0 :=
      (habs.upperMean_eq_absoluteMean hM.isUpperMean).trans hmean0
    rw [hM.map_sub] at hsub
    linarith

/-- Equivalence `(c) ↔ (d)` of **Theorem 8.5** (`\label{osszeno2}`, `banach-ruzsa-v4.tex`
lines 894–899): `f - g` is absolutely medial with `absoluteMean (f - g) = 0` if and only if `f` and
`g` are limit-commarginal. -/
theorem isAbsolutelyMedial_sub_and_absoluteMean_eq_zero_iff_isLimitCommarginal
    (f g : ℓ^∞(G, ℝ)) :
    (IsAbsolutelyMedial (f - g) ∧ absoluteMean (f - g) = 0) ↔ IsLimitCommarginal f g := by
  constructor
  · rintro ⟨habs, hmean0⟩
    have h1 := habs.isLimitCommarginal_const
    rw [hmean0, const_zero] at h1
    have h2 := h1.add (IsLimitCommarginal.refl g)
    simpa [sub_add_cancel] using h2
  · intro hfg
    have h1 : IsLimitCommarginal (f - g) (const G 0) := by
      simpa using hfg.sub (IsLimitCommarginal.refl g)
    exact h1.isAbsolutelyMedial_of_const

/-- **Theorem 8.5** (`\label{osszeno2}`, `banach-ruzsa-v4.tex` lines 887–911):
`M f = M g` holds for every full mean `M` if and only if `f` and `g` are limit-commarginal. -/
theorem forall_isFullMean_eq_iff_isLimitCommarginal (f g : ℓ^∞(G, ℝ)) :
    (∀ M : ℓ^∞(G, ℝ) → ℝ, IsFullMean M → M f = M g) ↔ IsLimitCommarginal f g :=
  (forall_isFullMean_eq_iff_isAbsolutelyMedial_sub f g).trans
    (isAbsolutelyMedial_sub_and_absoluteMean_eq_zero_iff_isLimitCommarginal f g)

/-- **Theorem 4.10** and **Theorem 8.5** (`\label{osszeno2}`,
`banach-ruzsa-v4.tex` lines 538–540 and 887–911):
The equality `Mbar f = Mbar g` holds for all upper means `Mbar` if and only if `f` and `g` are
limit-commarginal (`IsLimitCommarginal f g`). -/
theorem forall_isUpperMean_eq_iff_isLimitCommarginal (f g : ℓ^∞(G, ℝ)) :
    (∀ Mbar : ℓ^∞(G, ℝ) → ℝ, IsUpperMean Mbar → Mbar f = Mbar g) ↔ IsLimitCommarginal f g :=
  (forall_isUpperMean_eq_iff_forall_isFullMean_eq f g).trans
    (forall_isFullMean_eq_iff_isLimitCommarginal f g)

end Papers.arxiv_2511_18064
