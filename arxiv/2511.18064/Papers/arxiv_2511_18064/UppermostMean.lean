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

public import Papers.arxiv_2511_18064.Defs
public import Papers.arxiv_2511_18064.RestrictedAdditivity
public import Papers.arxiv_2511_18064.MeanEnvelope
public import Papers.arxiv_2511_18064.Tiles

/-!
# Uppermost and Lowest Means, Averages, and the Expansion Pseudomean

This module formalizes Section 5 (Theorem 5.1 and Definition 5.2), Section 6 (Definitions 6.1–6.2
and Theorems 6.3–6.4), and Section 7 (Theorem 7.1) of Sz. Gy. Révész and I. Z. Ruzsa,
*Densitometria I. Discrete groups* (`arXiv:2511.18064v1`,
`banach-ruzsa-v4.tex` lines 546–664 and 744–777):

* **Section 5**:
  * `Papers.arxiv_2511_18064.IsConvexTranslateComb`: finite convex combinations of translates
    `g(x) = ∑_{i=1}^n c_i f(x + t_i)` with `c_i ≥ 0` and `∑ c_i = 1`.
  * `Papers.arxiv_2511_18064.uppermostMean`, `Papers.arxiv_2511_18064.lowestMean`,
    `Papers.arxiv_2511_18064.IsAbsolutelyMedial`, `Papers.arxiv_2511_18064.absoluteMean`:
    **Definition 5.2** (`M*(f) = inf_g sup_x g(x)`, `M_*(f) = sup_g inf_x g(x)`).
  * `Papers.arxiv_2511_18064.isUpperMean_uppermostMean`,
    `Papers.arxiv_2511_18064.lowestMean_eq_conjugateMean_uppermostMean`,
    `Papers.arxiv_2511_18064.isLowerMean_lowestMean`,
    `Papers.arxiv_2511_18064.IsUpperMean.le_uppermostMean`,
    `Papers.arxiv_2511_18064.IsLowerMean.lowestMean_le`: **Theorem 5.1**.
* **Section 6**:
  * `Papers.arxiv_2511_18064.bAverage`: **Definition 6.1**
    (`(f | B)(t) = |B|⁻¹ ∑_{b ∈ B} f(b + t)`).
  * `Papers.arxiv_2511_18064.expansionPseudomean`: **Definition 6.2**
    (`E(f) = inf_{T ⋐ G} sup_{B ⋐ G} |B + T|⁻¹ ∑_{b ∈ B} f(b)`).
  * `Papers.arxiv_2511_18064.uppermostMean_eq_iInf_supVal_bAverage_of_nonneg`,
    `Papers.arxiv_2511_18064.uppermostMean_eq_expansionPseudomean_of_nonneg`,
    `Papers.arxiv_2511_18064.expansionPseudomean_eq_iInf_supVal_bAverage_of_nonneg`:
    **Theorem 6.3**.
  * `Papers.arxiv_2511_18064.uppermostMean_eq_iInf_supVal_bAverage`,
    `Papers.arxiv_2511_18064.lowestMean_eq_iSup_infVal_bAverage`: **Theorem 6.4**.
* **Section 7**:
  * `Papers.arxiv_2511_18064.expansionPseudomean_eq_min`: **Theorem 7.1**
    (`E(f) = min {sup f, M*(f^+)}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_18064

open Set Filter
open scoped ENNReal Pointwise Topology lp

variable {G : Type*} [AddCommGroup G]

/-! ### Section 5: Convex combinations of translates, uppermost mean, and lowest mean -/

/-- `IsConvexTranslateComb f g` means `g` is a finite convex combination of translates of `f`,
i.e., `g = ∑ i : Fin k, c i • translate (t i) f` with `c i ≥ 0` and `∑ i, c i = 1`
(`banach-ruzsa-v4.tex` lines 549–551). -/
def IsConvexTranslateComb (f g : ℓ^∞(G, ℝ)) : Prop :=
  ∃ (k : ℕ) (c : Fin k → ℝ) (t : Fin k → G),
    (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1) ∧ g = ∑ i, c i • translate (t i) f

theorem isConvexTranslateComb_def (f g : ℓ^∞(G, ℝ)) :
    IsConvexTranslateComb f g =
      (∃ (k : ℕ) (c : Fin k → ℝ) (t : Fin k → G),
        (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1) ∧ g = ∑ i, c i • translate (t i) f) := by rfl

@[simp]
theorem isConvexTranslateComb_iff {f g : ℓ^∞(G, ℝ)} :
    IsConvexTranslateComb f g ↔
      ∃ (k : ℕ) (c : Fin k → ℝ) (t : Fin k → G),
        (∀ i, 0 ≤ c i) ∧ (∑ i, c i = 1) ∧ g = ∑ i, c i • translate (t i) f := Iff.rfl

/-- Any convex combination of translates indexed by a `Fintype` satisfies
`IsConvexTranslateComb`. -/
theorem IsConvexTranslateComb.of_fintype {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (t : ι → G) (hc : ∀ i, 0 ≤ c i) (hsum : ∑ i, c i = 1) (f : ℓ^∞(G, ℝ)) :
    IsConvexTranslateComb f (∑ i, c i • translate (t i) f) := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, c ∘ e.symm, t ∘ e.symm, fun i ↦ hc (e.symm i),
    (Equiv.sum_comp e.symm c).trans hsum,
    (Equiv.sum_comp e.symm fun i ↦ c i • translate (t i) f).symm⟩

theorem IsConvexTranslateComb.finset {B : Finset G} (c : G → ℝ)
    (hc : ∀ b ∈ B, 0 ≤ c b) (hsum : ∑ b ∈ B, c b = 1) (f : ℓ^∞(G, ℝ)) :
    IsConvexTranslateComb f (∑ b ∈ B, c b • translate b f) := by
  rw [← Finset.sum_coe_sort B (fun b ↦ c b • translate b f)]
  exact IsConvexTranslateComb.of_fintype (fun b : ↥B ↦ c b.1) (fun b : ↥B ↦ b.1)
    (fun b ↦ hc b.1 b.2) (by rwa [Finset.sum_coe_sort B c]) f

theorem IsConvexTranslateComb.half_add_translate (t : G) (f : ℓ^∞(G, ℝ)) :
    IsConvexTranslateComb f ((2⁻¹ : ℝ) • (f + translate t f)) := by
  let c : Fin 2 → ℝ := fun _ ↦ 2⁻¹
  let s : Fin 2 → G := ![0, t]
  refine ⟨2, c, s, fun _ ↦ by positivity, by simp [c], ?_⟩
  simp [c, s, Fin.sum_univ_two, smul_add]

theorem IsConvexTranslateComb.trans {f g h : ℓ^∞(G, ℝ)}
    (hfg : IsConvexTranslateComb f g) (hgh : IsConvexTranslateComb g h) :
    IsConvexTranslateComb f h := by
  obtain ⟨k₁, c₁, t₁, hc₁, hsum₁, rfl⟩ := hfg
  obtain ⟨k₂, c₂, t₂, hc₂, hsum₂, rfl⟩ := hgh
  have heq :
      (∑ j : Fin k₂, c₂ j • translate (t₂ j) (∑ i : Fin k₁, c₁ i • translate (t₁ i) f)) =
        ∑ p : Fin k₂ × Fin k₁, (c₂ p.1 * c₁ p.2) • translate (t₂ p.1 + t₁ p.2) f := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [translate_finset_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [translate_smul, translate_translate, smul_smul]
  rw [heq]
  refine IsConvexTranslateComb.of_fintype (fun p : Fin k₂ × Fin k₁ ↦ c₂ p.1 * c₁ p.2)
    (fun p : Fin k₂ × Fin k₁ ↦ t₂ p.1 + t₁ p.2) (fun p ↦ mul_nonneg (hc₂ p.1) (hc₁ p.2)) ?_ f
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hsum₁, mul_one, hsum₂]

theorem IsConvexTranslateComb.smul {f g : ℓ^∞(G, ℝ)}
    (h : IsConvexTranslateComb f g) (a : ℝ) : IsConvexTranslateComb (a • f) (a • g) := by
  obtain ⟨k, c, t, hc, hsum, rfl⟩ := h
  refine ⟨k, c, t, hc, hsum, ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [translate_smul, smul_comm]

theorem IsConvexTranslateComb.neg {f g : ℓ^∞(G, ℝ)} (h : IsConvexTranslateComb f g) :
    IsConvexTranslateComb (-f) (-g) := by simpa using h.smul (-1 : ℝ)

theorem isConvexTranslateComb_neg_iff {f g : ℓ^∞(G, ℝ)} :
    IsConvexTranslateComb (-f) (-g) ↔ IsConvexTranslateComb f g :=
  ⟨fun h ↦ by simpa using h.neg, IsConvexTranslateComb.neg⟩

theorem IsConvexTranslateComb.infVal_le {f g : ℓ^∞(G, ℝ)}
    (h : IsConvexTranslateComb f g) (x : G) : infVal f ≤ g x := by
  obtain ⟨k, c, t, hc, hsum, rfl⟩ := h
  rw [lp.coeFn_sum, Finset.sum_apply]
  calc
    infVal f = (∑ i : Fin k, c i) * infVal f := by rw [hsum, one_mul]
    _ = ∑ i : Fin k, c i * infVal f := Finset.sum_mul _ _ _
    _ ≤ ∑ i : Fin k, (c i • translate (t i) f) x := Finset.sum_le_sum fun i _ ↦ by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, translate_apply]
      exact mul_le_mul_of_nonneg_left (Papers.arxiv_2511_18064.infVal_le f (x + t i)) (hc i)

theorem IsConvexTranslateComb.le_supVal {f g : ℓ^∞(G, ℝ)}
    (h : IsConvexTranslateComb f g) (x : G) : g x ≤ supVal f := by
  obtain ⟨k, c, t, hc, hsum, rfl⟩ := h
  rw [lp.coeFn_sum, Finset.sum_apply]
  calc
    (∑ i : Fin k, (c i • translate (t i) f) x) ≤ ∑ i : Fin k, c i * supVal f :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, translate_apply]
        exact mul_le_mul_of_nonneg_left (Papers.arxiv_2511_18064.le_supVal f (x + t i)) (hc i)
    _ = (∑ i : Fin k, c i) * supVal f := (Finset.sum_mul _ _ _).symm
    _ = supVal f := by rw [hsum, one_mul]

theorem IsConvexTranslateComb.supVal_le {f g : ℓ^∞(G, ℝ)} (h : IsConvexTranslateComb f g) :
    supVal g ≤ supVal f := supVal_le_iff.mpr h.le_supVal

theorem IsConvexTranslateComb.le_infVal {f g : ℓ^∞(G, ℝ)} (h : IsConvexTranslateComb f g) :
    infVal f ≤ infVal g := le_infVal_iff.mpr h.infVal_le

theorem IsConvexTranslateComb.upperMean_eq {Mbar : ℓ^∞(G, ℝ) → ℝ}
    {f g : ℓ^∞(G, ℝ)} (h : IsConvexTranslateComb f g) (hM : IsUpperMean Mbar) :
    Mbar g = Mbar f := by
  obtain ⟨k, c, t, _, hsum, rfl⟩ := h
  rw [hM.general_restricted_additivity_finset Finset.univ c t f (by linarith), hsum, one_mul]

theorem IsConvexTranslateComb.translate (t : G) (f : ℓ^∞(G, ℝ)) :
    IsConvexTranslateComb f (Papers.arxiv_2511_18064.translate t f) :=
  ⟨1, fun _ ↦ 1, fun _ ↦ t, fun _ ↦ zero_le_one, by simp, by simp⟩

theorem IsConvexTranslateComb.refl (f : ℓ^∞(G, ℝ)) : IsConvexTranslateComb f f := by
  simpa using IsConvexTranslateComb.translate (0 : G) f

theorem IsConvexTranslateComb.dyadicAvg (t : G) (n : ℕ) (f : ℓ^∞(G, ℝ)) :
    IsConvexTranslateComb f (Papers.arxiv_2511_18064.dyadicAvg t n f) := by
  induction n with
  | zero => rw [dyadicAvg_zero]; exact IsConvexTranslateComb.refl f
  | succ n ih =>
    rw [dyadicAvg_succ]
    exact ih.trans (IsConvexTranslateComb.half_add_translate ((2 ^ n : ℕ) • t) _)

/-- **Definition 5.2** (`banach-ruzsa-v4.tex` lines 553 and 576–578):
The *uppermost mean* `M*(f) = inf_g sup_x g(x)` over all finite convex combinations `g` of
translates of `f`. -/
def uppermostMean (f : ℓ^∞(G, ℝ)) : ℝ :=
  sInf (supVal '' {g : ℓ^∞(G, ℝ) | IsConvexTranslateComb f g})

theorem uppermostMean_def (f : ℓ^∞(G, ℝ)) :
    uppermostMean f = sInf (supVal '' {g : ℓ^∞(G, ℝ) | IsConvexTranslateComb f g}) := by rfl

/-- **Definition 5.2** (`banach-ruzsa-v4.tex` lines 554 and 576–578):
The *lowest mean* `M_*(f) = sup_g inf_x g(x)` over all finite convex combinations `g` of
translates of `f`. -/
def lowestMean (f : ℓ^∞(G, ℝ)) : ℝ :=
  sSup (infVal '' {g : ℓ^∞(G, ℝ) | IsConvexTranslateComb f g})

theorem lowestMean_def (f : ℓ^∞(G, ℝ)) :
    lowestMean f = sSup (infVal '' {g : ℓ^∞(G, ℝ) | IsConvexTranslateComb f g}) := by rfl

/-- **Definition 5.2** (`banach-ruzsa-v4.tex` lines 580–582):
A bounded function `f : ℓ^∞(G, ℝ)` is *absolutely medial* if its uppermost and lowest means
coincide (`M*(f) = M_*(f)`). -/
def IsAbsolutelyMedial (f : ℓ^∞(G, ℝ)) : Prop :=
  uppermostMean f = lowestMean f

theorem isAbsolutelyMedial_def (f : ℓ^∞(G, ℝ)) :
    IsAbsolutelyMedial f = (uppermostMean f = lowestMean f) := by rfl

@[simp]
theorem isAbsolutelyMedial_iff {f : ℓ^∞(G, ℝ)} :
    IsAbsolutelyMedial f ↔ uppermostMean f = lowestMean f := Iff.rfl

/-- **Definition 5.2** (`banach-ruzsa-v4.tex` lines 580–582):
The *absolute mean* `M_abs(f)` of an absolutely medial function `f`. -/
def absoluteMean (f : ℓ^∞(G, ℝ)) : ℝ :=
  uppermostMean f

theorem absoluteMean_def (f : ℓ^∞(G, ℝ)) : absoluteMean f = uppermostMean f := by rfl

private theorem uppermostSet_nonempty (f : ℓ^∞(G, ℝ)) :
    (supVal '' {g : ℓ^∞(G, ℝ) | IsConvexTranslateComb f g}).Nonempty :=
  ⟨supVal f, f, IsConvexTranslateComb.refl f, rfl⟩

private theorem uppermostSet_bddBelow (f : ℓ^∞(G, ℝ)) :
    BddBelow (supVal '' {g : ℓ^∞(G, ℝ) | IsConvexTranslateComb f g}) := by
  refine ⟨infVal f, ?_⟩; rintro _ ⟨g, hg, rfl⟩; exact (hg.infVal_le 0).trans (le_supVal g 0)

private theorem lowestSet_nonempty (f : ℓ^∞(G, ℝ)) :
    (infVal '' {g : ℓ^∞(G, ℝ) | IsConvexTranslateComb f g}).Nonempty :=
  ⟨infVal f, f, IsConvexTranslateComb.refl f, rfl⟩

private theorem lowestSet_bddAbove (f : ℓ^∞(G, ℝ)) :
    BddAbove (infVal '' {g : ℓ^∞(G, ℝ) | IsConvexTranslateComb f g}) := by
  refine ⟨supVal f, ?_⟩; rintro _ ⟨g, hg, rfl⟩; exact (infVal_le g 0).trans (hg.le_supVal 0)

theorem uppermostMean_le_of_isConvexTranslateComb {f g : ℓ^∞(G, ℝ)}
    (h : IsConvexTranslateComb f g) : uppermostMean f ≤ supVal g :=
  csInf_le (uppermostSet_bddBelow f) ⟨g, h, rfl⟩

theorem le_lowestMean_of_isConvexTranslateComb {f g : ℓ^∞(G, ℝ)}
    (h : IsConvexTranslateComb f g) : infVal g ≤ lowestMean f :=
  le_csSup (lowestSet_bddAbove f) ⟨g, h, rfl⟩

theorem uppermostMean_le_supVal (f : ℓ^∞(G, ℝ)) : uppermostMean f ≤ supVal f :=
  uppermostMean_le_of_isConvexTranslateComb (IsConvexTranslateComb.refl f)

theorem infVal_le_uppermostMean (f : ℓ^∞(G, ℝ)) : infVal f ≤ uppermostMean f := by
  refine le_csInf (uppermostSet_nonempty f) ?_
  rintro _ ⟨g, hg, rfl⟩; exact (hg.infVal_le 0).trans (le_supVal g 0)

theorem exists_isConvexTranslateComb_supVal_lt (f : ℓ^∞(G, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℓ^∞(G, ℝ), IsConvexTranslateComb f g ∧ supVal g < uppermostMean f + ε := by
  obtain ⟨_, ⟨g, hg, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (uppermostSet_nonempty f) (lt_add_of_pos_right (uppermostMean f) hε)
  exact ⟨g, hg, hlt⟩

theorem exists_isConvexTranslateComb_lt_infVal (f : ℓ^∞(G, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℓ^∞(G, ℝ), IsConvexTranslateComb f g ∧ lowestMean f - ε < infVal g := by
  obtain ⟨_, ⟨g, hg, rfl⟩, hlt⟩ :=
    exists_lt_of_lt_csSup (lowestSet_nonempty f) (sub_lt_self (lowestMean f) hε)
  exact ⟨g, hg, hlt⟩

private theorem supVal_smul_of_nonneg {a : ℝ} (ha : 0 ≤ a) (g : ℓ^∞(G, ℝ)) :
    supVal (a • g) = a * supVal g := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_smul, zero_mul, ← const_zero, supVal_const]
  · apply le_antisymm (supVal_le_iff.mpr fun x ↦ mul_le_mul_of_nonneg_left (le_supVal g x) ha)
    have h : supVal g ≤ a⁻¹ * supVal (a • g) :=
      supVal_le_iff.mpr fun x ↦ (le_inv_mul_iff₀ ha_pos).mpr (le_supVal (a • g) x)
    calc
      a * supVal g ≤ a * (a⁻¹ * supVal (a • g)) := mul_le_mul_of_nonneg_left h ha
      _ = supVal (a • g) := by rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ha_pos), one_mul]

/-- **Theorem 5.1** (`\label{lf}`, `banach-ruzsa-v4.tex` lines 557–567):
The uppermost mean `M* = uppermostMean` is an upper mean. -/
theorem isUpperMean_uppermostMean : IsUpperMean (uppermostMean (G := G)) where
  norming := fun c ↦ le_antisymm
    ((uppermostMean_le_supVal (const G c)).trans (supVal_const c).le)
    ((infVal_const c).symm.le.trans (infVal_le_uppermostMean (const G c)))
  mono := fun f₁ f₂ hle ↦ by
    refine le_csInf (uppermostSet_nonempty f₂) ?_
    rintro _ ⟨g₂, ⟨k, c, t, hc, hsum, rfl⟩, rfl⟩
    let g₁ : ℓ^∞(G, ℝ) := ∑ i : Fin k, c i • translate (t i) f₁
    refine (uppermostMean_le_of_isConvexTranslateComb ⟨k, c, t, hc, hsum, rfl⟩).trans
      (supVal_le_iff.mpr fun x ↦ (?_ : g₁ x ≤ _).trans (le_supVal _ x))
    simp only [g₁, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      translate_apply]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle (x + t i)) (hc i)
  homog := fun a f ha ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_smul, zero_mul, ← const_zero]
      exact le_antisymm ((uppermostMean_le_supVal (const G 0)).trans (supVal_const 0).le)
        ((infVal_const 0).symm.le.trans (infVal_le_uppermostMean (const G 0)))
    · apply le_antisymm
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨g, hg, hlt⟩ := exists_isConvexTranslateComb_supVal_lt f (div_pos hε ha_pos)
        calc
          uppermostMean (a • f) ≤ supVal (a • g) :=
            uppermostMean_le_of_isConvexTranslateComb (hg.smul a)
          _ = a * supVal g := supVal_smul_of_nonneg ha g
          _ ≤ a * (uppermostMean f + ε / a) := mul_le_mul_of_nonneg_left hlt.le ha
          _ = a * uppermostMean f + ε := by rw [mul_add, mul_div_cancel₀ _ (ne_of_gt ha_pos)]
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨g, hg, hlt⟩ := exists_isConvexTranslateComb_supVal_lt (a • f) hε
        have hg' : IsConvexTranslateComb f (a⁻¹ • g) := by
          simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt ha_pos)] using hg.smul a⁻¹
        have h1 : uppermostMean f ≤ a⁻¹ * supVal g := by
          simpa [supVal_smul_of_nonneg (inv_nonneg.mpr ha)] using
            uppermostMean_le_of_isConvexTranslateComb hg'
        have h2 : a * uppermostMean f ≤ supVal g := by
          calc
            a * uppermostMean f ≤ a * (a⁻¹ * supVal g) := mul_le_mul_of_nonneg_left h1 ha
            _ = supVal g := by rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ha_pos), one_mul]
        linarith
  subadd := fun f₁ f₂ ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨g₁, ⟨k₁, c₁, t₁, hc₁, hsum₁, rfl⟩, hlt₁⟩ :=
      exists_isConvexTranslateComb_supVal_lt f₁ (half_pos hε)
    obtain ⟨g₂, ⟨k₂, c₂, t₂, hc₂, hsum₂, rfl⟩, hlt₂⟩ :=
      exists_isConvexTranslateComb_supVal_lt f₂ (half_pos hε)
    let g : ℓ^∞(G, ℝ) :=
      ∑ p : Fin k₁ × Fin k₂, (c₁ p.1 * c₂ p.2) • translate (t₁ p.1 + t₂ p.2) (f₁ + f₂)
    have hg : IsConvexTranslateComb (f₁ + f₂) g := by
      refine IsConvexTranslateComb.of_fintype (fun p : Fin k₁ × Fin k₂ ↦ c₁ p.1 * c₂ p.2)
        (fun p : Fin k₁ × Fin k₂ ↦ t₁ p.1 + t₂ p.2)
        (fun p ↦ mul_nonneg (hc₁ p.1) (hc₂ p.2)) ?_ (f₁ + f₂)
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hsum₂, mul_one, hsum₁]
    have hsup : supVal g ≤ supVal (∑ i : Fin k₁, c₁ i • translate (t₁ i) f₁) +
        supVal (∑ j : Fin k₂, c₂ j • translate (t₂ j) f₂) := by
      rw [supVal_le_iff]
      intro x
      let g₁' := ∑ i : Fin k₁, c₁ i • translate (t₁ i) f₁
      let g₂' := ∑ j : Fin k₂, c₂ j • translate (t₂ j) f₂
      have hgx : g x = (∑ j : Fin k₂, c₂ j * g₁' (x + t₂ j)) +
          (∑ i : Fin k₁, c₁ i * g₂' (x + t₁ i)) := by
        simp only [g, g₁', g₂', lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul, translate_apply, lp.coeFn_add, Pi.add_apply]
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show x + (t₁ i + t₂ j) = x + t₂ j + t₁ i by abel]; ring
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show x + (t₁ i + t₂ j) = x + t₁ i + t₂ j by abel]; ring
      rw [hgx]
      have hle₁ : (∑ j : Fin k₂, c₂ j * g₁' (x + t₂ j)) ≤ supVal g₁' := by
        calc
          (∑ j : Fin k₂, c₂ j * g₁' (x + t₂ j)) ≤ ∑ j : Fin k₂, c₂ j * supVal g₁' :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (le_supVal g₁' _) (hc₂ j)
          _ = (∑ j : Fin k₂, c₂ j) * supVal g₁' := (Finset.sum_mul _ _ _).symm
          _ = supVal g₁' := by rw [hsum₂, one_mul]
      have hle₂ : (∑ i : Fin k₁, c₁ i * g₂' (x + t₁ i)) ≤ supVal g₂' := by
        calc
          (∑ i : Fin k₁, c₁ i * g₂' (x + t₁ i)) ≤ ∑ i : Fin k₁, c₁ i * supVal g₂' :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_supVal g₂' _) (hc₁ i)
          _ = (∑ i : Fin k₁, c₁ i) * supVal g₂' := (Finset.sum_mul _ _ _).symm
          _ = supVal g₂' := by rw [hsum₁, one_mul]
      exact add_le_add hle₁ hle₂
    linarith [uppermostMean_le_of_isConvexTranslateComb hg]
  restricted_add := fun f t ↦ by
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨g, ⟨k, c, s, hc, hsum, rfl⟩, hlt⟩ :=
        exists_isConvexTranslateComb_supVal_lt f (half_pos hε)
      let g' : ℓ^∞(G, ℝ) := ∑ i : Fin k, c i • translate (s i) (f + translate t f)
      have hg' : IsConvexTranslateComb (f + translate t f) g' := ⟨k, c, s, hc, hsum, rfl⟩
      have hsup : supVal g' ≤ 2 * supVal (∑ i : Fin k, c i • translate (s i) f) := by
        let g₀ := ∑ i : Fin k, c i • translate (s i) f
        have hg'eq : g' = g₀ + translate t g₀ := by
          dsimp [g', g₀]
          rw [translate_finset_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [translate_add, smul_add, translate_smul, translate_translate,
            translate_translate, add_comm t (s i)]
        rw [hg'eq, supVal_le_iff]
        intro x
        rw [lp.coeFn_add, Pi.add_apply, translate_apply]
        linarith [le_supVal g₀ x, le_supVal g₀ (x + t)]
      linarith [uppermostMean_le_of_isConvexTranslateComb hg']
    · refine le_csInf (uppermostSet_nonempty (f + translate t f)) ?_
      rintro _ ⟨g, hg, rfl⟩
      have hf' : IsConvexTranslateComb f ((2⁻¹ : ℝ) • g) :=
        (IsConvexTranslateComb.half_add_translate t f).trans (hg.smul 2⁻¹)
      have h1 := uppermostMean_le_of_isConvexTranslateComb hf'
      rw [supVal_smul_of_nonneg (by positivity)] at h1
      linarith

/-- **Theorem 5.1** (`\label{lf}`, `banach-ruzsa-v4.tex` lines 557–560):
The lowest mean `M_* = lowestMean` is the conjugate lower mean of `M* = uppermostMean`. -/
theorem lowestMean_eq_conjugateMean_uppermostMean :
    lowestMean (G := G) = conjugateMean uppermostMean := by
  ext f; rw [conjugateMean_apply]
  apply le_antisymm
  · refine csSup_le (lowestSet_nonempty f) ?_
    rintro _ ⟨g, hg, rfl⟩
    have h1 := uppermostMean_le_of_isConvexTranslateComb hg.neg
    rw [supVal_neg] at h1; linarith
  · rw [neg_le]
    refine le_csInf (uppermostSet_nonempty (-f)) ?_
    rintro _ ⟨g, hg, rfl⟩
    have hg' : IsConvexTranslateComb f (-g) := by simpa using hg.neg
    have h1 := le_lowestMean_of_isConvexTranslateComb hg'
    rw [infVal_neg] at h1; linarith

theorem lowestMean_apply (f : ℓ^∞(G, ℝ)) : lowestMean f = -uppermostMean (-f) :=
  (congr_fun lowestMean_eq_conjugateMean_uppermostMean f).trans
    (conjugateMean_apply uppermostMean f)

/-- **Theorem 5.1** (`\label{lf}`, `banach-ruzsa-v4.tex` lines 557–560):
The lowest mean `M_* = lowestMean` is a lower mean. -/
theorem isLowerMean_lowestMean : IsLowerMean (lowestMean (G := G)) := by
  rw [lowestMean_eq_conjugateMean_uppermostMean]
  exact isUpperMean_uppermostMean.isLowerMean_conjugate

/-- **Theorem 5.1** (`\label{lf}`, `banach-ruzsa-v4.tex` lines 558–570):
Among all upper means `Mbar`, the uppermost mean `M* = uppermostMean` is maximal:
`Mbar f ≤ uppermostMean f` for all `f : ℓ^∞(G, ℝ)`. -/
theorem IsUpperMean.le_uppermostMean {Mbar : ℓ^∞(G, ℝ) → ℝ} (hM : IsUpperMean Mbar)
    (f : ℓ^∞(G, ℝ)) : Mbar f ≤ uppermostMean f := by
  refine le_csInf (uppermostSet_nonempty f) ?_
  rintro _ ⟨g, hg, rfl⟩; rw [← hg.upperMean_eq hM]; exact hM.le_supVal g

/-- **Theorem 5.1** (`\label{lf}`, `banach-ruzsa-v4.tex` lines 558–571):
Among all lower means `Munder`, the lowest mean `M_* = lowestMean` is minimal:
`lowestMean f ≤ Munder f` for all `f : ℓ^∞(G, ℝ)`. -/
theorem IsLowerMean.lowestMean_le {Munder : ℓ^∞(G, ℝ) → ℝ} (hM : IsLowerMean Munder)
    (f : ℓ^∞(G, ℝ)) : lowestMean f ≤ Munder f := by
  have h := hM.isUpperMean_conjugate.le_uppermostMean (-f)
  rw [conjugateMean_apply, neg_neg] at h; rw [lowestMean_apply]; linarith

theorem lowestMean_le_uppermostMean (f : ℓ^∞(G, ℝ)) : lowestMean f ≤ uppermostMean f := by
  rw [lowestMean_eq_conjugateMean_uppermostMean]
  exact isUpperMean_uppermostMean.conjugateMean_le f

theorem uppermostMean_add_const (f : ℓ^∞(G, ℝ)) (c : ℝ) :
    uppermostMean (f + const G c) = uppermostMean f + c :=
  isUpperMean_uppermostMean.add_const f c

theorem lowestMean_add_const (f : ℓ^∞(G, ℝ)) (c : ℝ) :
    lowestMean (f + const G c) = lowestMean f + c :=
  isLowerMean_lowestMean.add_const f c

/-! ### Section 6: Uppermost mean as average and the expansion pseudomean -/

local instance instNonemptyFinsetNonempty : Nonempty {B : Finset G // B.Nonempty} :=
  ⟨⟨{0}, Finset.singleton_nonempty 0⟩⟩

private theorem exists_lt_of_lt_supVal {f : ℓ^∞(G, ℝ)} {a : ℝ} (h : a < supVal f) :
    ∃ x : G, a < f x := by
  rw [supVal_def] at h; exact (lt_ciSup_iff (bddAbove_range f)).mp h

/-- **Definition 6.1** (`banach-ruzsa-v4.tex` lines 605–608):
Given a finite set `B ⊆ G`, the *`B`-average (conditional expectation)* of `f : ℓ^∞(G, ℝ)` is
`(f | B)(t) = |B|⁻¹ ∑_{b ∈ B} f(b + t)`. -/
def bAverage (B : Finset G) (f : ℓ^∞(G, ℝ)) : ℓ^∞(G, ℝ) :=
  (B.card : ℝ)⁻¹ • ∑ b ∈ B, translate b f

theorem bAverage_def (B : Finset G) (f : ℓ^∞(G, ℝ)) :
    bAverage B f = (B.card : ℝ)⁻¹ • ∑ b ∈ B, translate b f := by rfl

@[simp]
theorem bAverage_apply (B : Finset G) (f : ℓ^∞(G, ℝ)) (t : G) :
    bAverage B f t = (B.card : ℝ)⁻¹ * ∑ b ∈ B, f (b + t) := by
  rw [bAverage_def, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_sum, Finset.sum_apply]
  simp [add_comm]

theorem bAverage_neg (B : Finset G) (f : ℓ^∞(G, ℝ)) : bAverage B (-f) = -bAverage B f := by
  ext t; simp [Finset.sum_neg_distrib]

theorem bAverage_add_const {B : Finset G} (hB : B.Nonempty) (f : ℓ^∞(G, ℝ)) (c : ℝ) :
    bAverage B (f + const G c) = bAverage B f + const G c := by
  have hcard : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  ext t
  simp only [bAverage_apply, lp.coeFn_add, Pi.add_apply, const_apply, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul]
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

theorem isConvexTranslateComb_bAverage {B : Finset G} (hB : B.Nonempty) (f : ℓ^∞(G, ℝ)) :
    IsConvexTranslateComb f (bAverage B f) := by
  have hcard_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  rw [bAverage_def, Finset.smul_sum]
  refine IsConvexTranslateComb.finset (fun _ ↦ (B.card : ℝ)⁻¹)
    (fun _ _ ↦ by positivity) ?_ f
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hcard_pos)]

/-- **Definition 6.2** (`banach-ruzsa-v4.tex` lines 610–613):
The *expansion pseudomean* of a bounded function `f : ℓ^∞(G, ℝ)`:
`E(f) = inf_{T ⋐ G} sup_{B ⋐ G} |B + T|⁻¹ ∑_{b ∈ B} f(b)`. -/
def expansionPseudomean [DecidableEq G] (f : ℓ^∞(G, ℝ)) : ℝ :=
  ⨅ T : {T : Finset G // T.Nonempty},
    ⨆ B : {B : Finset G // B.Nonempty},
      ((B.1 + T.1).card : ℝ)⁻¹ * ∑ b ∈ B.1, f b

theorem expansionPseudomean_def [DecidableEq G] (f : ℓ^∞(G, ℝ)) :
    expansionPseudomean f =
      ⨅ T : {T : Finset G // T.Nonempty},
        ⨆ B : {B : Finset G // B.Nonempty},
          ((B.1 + T.1).card : ℝ)⁻¹ * ∑ b ∈ B.1, f b := by rfl

private theorem card_le_card_add_right [DecidableEq G] (B : Finset G) {T : Finset G}
    (hT : T.Nonempty) : B.card ≤ (B + T).card := by
  obtain ⟨t₀, ht₀⟩ := hT
  have hsub : B.image (· + t₀) ⊆ B + T := fun x hx ↦ by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx; exact Finset.add_mem_add hb ht₀
  rw [← Finset.card_image_of_injective B (add_left_injective t₀)]
  exact Finset.card_le_card hsub

private theorem bddAbove_expansionInner [DecidableEq G] (f : ℓ^∞(G, ℝ))
    (T : {T : Finset G // T.Nonempty}) :
    BddAbove (range fun B : {B : Finset G // B.Nonempty} ↦
      ((B.1 + T.1).card : ℝ)⁻¹ * ∑ b ∈ B.1, f b) := by
  refine ⟨‖f‖, ?_⟩
  rintro _ ⟨B, rfl⟩
  have hBT_pos : (0 : ℝ) < ((B.1 + T.1).card : ℝ) := by exact_mod_cast (B.2.add T.2).card_pos
  have hB_le : (B.1.card : ℝ) ≤ ((B.1 + T.1).card : ℝ) := by
    exact_mod_cast card_le_card_add_right B.1 T.2
  calc
    ((B.1 + T.1).card : ℝ)⁻¹ * ∑ b ∈ B.1, f b
        ≤ ((B.1 + T.1).card : ℝ)⁻¹ * ∑ _b ∈ B.1, ‖f‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ apply_le_norm f b) (by positivity)
    _ = ((B.1 + T.1).card : ℝ)⁻¹ * ((B.1.card : ℝ) * ‖f‖) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((B.1 + T.1).card : ℝ)⁻¹ * (((B.1 + T.1).card : ℝ) * ‖f‖) := by gcongr
    _ = ‖f‖ := inv_mul_cancel_left₀ (ne_of_gt hBT_pos) ‖f‖

private theorem bddBelow_expansionOuter [DecidableEq G] (f : ℓ^∞(G, ℝ)) :
    BddBelow (range fun T : {T : Finset G // T.Nonempty} ↦
      ⨆ B : {B : Finset G // B.Nonempty}, ((B.1 + T.1).card : ℝ)⁻¹ * ∑ b ∈ B.1, f b) := by
  refine ⟨-‖f‖, ?_⟩
  rintro _ ⟨T, rfl⟩
  let B₀ : {B : Finset G // B.Nonempty} := ⟨{0}, Finset.singleton_nonempty 0⟩
  refine (?_ : -‖f‖ ≤ ((B₀.1 + T.1).card : ℝ)⁻¹ * ∑ b ∈ B₀.1, f b).trans
    (le_ciSup (bddAbove_expansionInner f T) B₀)
  have hBT_pos : (0 : ℝ) < ((B₀.1 + T.1).card : ℝ) := by exact_mod_cast (B₀.2.add T.2).card_pos
  have hB_le : (B₀.1.card : ℝ) ≤ ((B₀.1 + T.1).card : ℝ) := by
    exact_mod_cast card_le_card_add_right B₀.1 T.2
  calc
    -‖f‖ = ((B₀.1 + T.1).card : ℝ)⁻¹ * (-(((B₀.1 + T.1).card : ℝ) * ‖f‖)) := by
      rw [mul_neg, inv_mul_cancel_left₀ (ne_of_gt hBT_pos)]
    _ ≤ ((B₀.1 + T.1).card : ℝ)⁻¹ * (-((B₀.1.card : ℝ) * ‖f‖)) :=
      mul_le_mul_of_nonneg_left (neg_le_neg (mul_le_mul_of_nonneg_right hB_le (norm_nonneg f)))
        (by positivity)
    _ = ((B₀.1 + T.1).card : ℝ)⁻¹ * ∑ _b ∈ B₀.1, (-‖f‖) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((B₀.1 + T.1).card : ℝ)⁻¹ * ∑ b ∈ B₀.1, f b :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ neg_norm_le_apply f b) (by positivity)

private theorem bddBelow_supVal_bAverage (f : ℓ^∞(G, ℝ)) :
    BddBelow (range fun B : {B : Finset G // B.Nonempty} ↦ supVal (bAverage B.1 f)) := by
  refine ⟨uppermostMean f, ?_⟩
  rintro _ ⟨B, rfl⟩
  exact uppermostMean_le_of_isConvexTranslateComb (isConvexTranslateComb_bAverage B.2 f)

private theorem bddAbove_infVal_bAverage (f : ℓ^∞(G, ℝ)) :
    BddAbove (range fun B : {B : Finset G // B.Nonempty} ↦ infVal (bAverage B.1 f)) := by
  refine ⟨lowestMean f, ?_⟩
  rintro _ ⟨B, rfl⟩
  exact le_lowestMean_of_isConvexTranslateComb (isConvexTranslateComb_bAverage B.2 f)

/-- First inequality of **Theorem 6.3** (`banach-ruzsa-v4.tex` lines 622–623):
`M*(f) ≤ inf_{B ⋐ G} sup (f | B)` for every `f : ℓ^∞(G, ℝ)`. -/
theorem uppermostMean_le_iInf_supVal_bAverage (f : ℓ^∞(G, ℝ)) :
    uppermostMean f ≤ ⨅ B : {B : Finset G // B.Nonempty}, supVal (bAverage B.1 f) :=
  le_ciInf fun B ↦ uppermostMean_le_of_isConvexTranslateComb (isConvexTranslateComb_bAverage B.2 f)

/-- Second inequality of **Theorem 6.3** (`banach-ruzsa-v4.tex` lines 625–635):
If `f ≥ 0`, then `inf_{B ⋐ G} sup (f | B) ≤ E(f)`. -/
private theorem iInf_supVal_bAverage_le_expansionPseudomean_of_nonneg [DecidableEq G]
    {f : ℓ^∞(G, ℝ)} (hf : ∀ x : G, 0 ≤ f x) :
    (⨅ B : {B : Finset G // B.Nonempty}, supVal (bAverage B.1 f)) ≤
      expansionPseudomean f := by
  set M₁ : ℝ := ⨅ B : {B : Finset G // B.Nonempty}, supVal (bAverage B.1 f)
  have hM₁_nonneg : 0 ≤ M₁ :=
    (isUpperMean_uppermostMean.nonneg_of_nonneg hf).trans (uppermostMean_le_iInf_supVal_bAverage f)
  rw [expansionPseudomean_def]
  refine le_ciInf fun T ↦ ?_
  rcases eq_or_lt_of_le hM₁_nonneg with hM₁_zero | hM₁_pos
  · rw [← hM₁_zero]
    let B₀ : {B : Finset G // B.Nonempty} := ⟨{0}, Finset.singleton_nonempty 0⟩
    refine (mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ ↦ hf b)).trans
      (le_ciSup (bddAbove_expansionInner f T) B₀)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := ε / (2 * M₁)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨C, hC_ne, hTC_lt⟩ := exists_finset_card_add_div_lt T.1 hδ
    have hC_pos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hC_ne.card_pos
    have hCT_lt : ((C + T.1).card : ℝ) < (1 + δ) * (C.card : ℝ) := by
      rw [add_comm C T.1]; exact (div_lt_iff₀ hC_pos).mp hTC_lt
    have hlt_sup : M₁ / (1 + δ) < supVal (bAverage C f) :=
      (div_lt_self hM₁_pos (by linarith)).trans_le
        (ciInf_le (bddBelow_supVal_bAverage f) ⟨C, hC_ne⟩)
    obtain ⟨t, ht⟩ := exists_lt_of_lt_supVal hlt_sup
    let B : Finset G := C.image (· + t)
    have hB_ne : B.Nonempty := hC_ne.image _
    have hB_sum : (∑ b ∈ B, f b) = (C.card : ℝ) * bAverage C f t := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ add_left_injective t h, bAverage_apply,
        ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hC_pos), one_mul]
    have hBT_card : (B + T.1).card = (C + T.1).card := by
      have heq : B + T.1 = (C + T.1).image (· + t) := by
        ext x
        simp only [B, Finset.mem_add, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨c, hc, rfl⟩, s, hs, rfl⟩
          exact ⟨c + s, ⟨c, hc, s, hs, rfl⟩, by abel⟩
        · rintro ⟨_, ⟨c, hc, s, hs, rfl⟩, rfl⟩
          exact ⟨c + t, ⟨c, hc, rfl⟩, s, hs, by abel⟩
      rw [heq, Finset.card_image_of_injective _ (add_left_injective t)]
    have hBT_pos : (0 : ℝ) < ((B + T.1).card : ℝ) := by exact_mod_cast (hB_ne.add T.2).card_pos
    have hsum_ge : (C.card : ℝ) * (M₁ / (1 + δ)) ≤ ∑ b ∈ B, f b := by
      rw [hB_sum]; exact mul_le_mul_of_nonneg_left ht.le hC_pos.le
    have hquot_ge : M₁ / (1 + δ) ^ 2 ≤ ((B + T.1).card : ℝ)⁻¹ * ∑ b ∈ B, f b := by
      calc
        M₁ / (1 + δ) ^ 2 = ((1 + δ) * (C.card : ℝ))⁻¹ * ((C.card : ℝ) * (M₁ / (1 + δ))) := by
          field_simp
        _ ≤ ((B + T.1).card : ℝ)⁻¹ * ∑ b ∈ B, f b :=
          mul_le_mul (inv_anti₀ hBT_pos (by rw [hBT_card]; exact hCT_lt.le))
            hsum_ge (by positivity) (by positivity)
    have hδ_bound : M₁ - ε ≤ M₁ / (1 + δ) ^ 2 := by
      have hε_eq : ε = 2 * M₁ * δ := by dsimp [δ]; rw [mul_div_cancel₀ _ (by positivity)]
      rw [hε_eq, le_div_iff₀ (by positivity)]
      have hring : M₁ - (M₁ - 2 * M₁ * δ) * (1 + δ) ^ 2 = M₁ * δ ^ 2 * (3 + 2 * δ) := by ring
      have hpos : 0 ≤ M₁ * δ ^ 2 * (3 + 2 * δ) := by positivity
      linarith
    have hle_sup := le_ciSup (bddAbove_expansionInner f T) ⟨B, hB_ne⟩
    dsimp at hle_sup
    linarith

/-- Third inequality of **Theorem 6.3** (`banach-ruzsa-v4.tex` lines 636–648):
If `f ≥ 0`, then `E(f) ≤ M*(f)`. -/
private theorem expansionPseudomean_le_uppermostMean_of_nonneg [DecidableEq G]
    {f : ℓ^∞(G, ℝ)} (hf : ∀ x : G, 0 ≤ f x) :
    expansionPseudomean f ≤ uppermostMean f := by
  refine le_csInf (uppermostSet_nonempty f) ?_
  rintro _ ⟨g, ⟨k, c, t, hc, hsum, rfl⟩, rfl⟩
  have hk : Nonempty (Fin k) := by
    by_contra hne
    have : IsEmpty (Fin k) := not_nonempty_iff.mp hne
    have : (∑ i : Fin k, c i) = 0 := Finset.sum_of_isEmpty _
    linarith
  let T : Finset G := Finset.univ.image fun i : Fin k ↦ -t i
  have hT_ne : T.Nonempty := Finset.univ_nonempty.image _
  rw [expansionPseudomean_def]
  refine (ciInf_le (bddBelow_expansionOuter f) ⟨T, hT_ne⟩).trans (ciSup_le fun B ↦ ?_)
  let A : Finset G := B.1 + T
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (B.2.add hT_ne).card_pos
  have hsum_le : ∀ i : Fin k, (∑ b ∈ B.1, f b) ≤ ∑ a ∈ A, f (a + t i) := fun i ↦ by
    have hsub : B.1.image (· + -t i) ⊆ A := fun x hx ↦ by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.add_mem_add hb (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    calc
      (∑ b ∈ B.1, f b) = ∑ b ∈ B.1, f ((b + -t i) + t i) :=
        Finset.sum_congr rfl fun b _ ↦ by rw [neg_add_cancel_right]
      _ = ∑ a ∈ B.1.image (· + -t i), f (a + t i) :=
        (Finset.sum_image (f := fun a ↦ f (a + t i))
          fun _ _ _ _ h ↦ add_left_injective (-t i) h).symm
      _ ≤ ∑ a ∈ A, f (a + t i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ ↦ hf (a + t i)
  let g₀ : ℓ^∞(G, ℝ) := ∑ i : Fin k, c i • translate (t i) f
  have hB_le_A : (∑ b ∈ B.1, f b) ≤ (A.card : ℝ) * supVal g₀ := by
    calc
      (∑ b ∈ B.1, f b) = (∑ i : Fin k, c i) * ∑ b ∈ B.1, f b := by rw [hsum, one_mul]
      _ = ∑ i : Fin k, c i * ∑ b ∈ B.1, f b := Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin k, c i * ∑ a ∈ A, f (a + t i) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hsum_le i) (hc i)
      _ = ∑ a ∈ A, g₀ a := by
        simp only [g₀, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul, translate_apply, Finset.mul_sum]
        exact Finset.sum_comm
      _ ≤ ∑ _a ∈ A, supVal g₀ := Finset.sum_le_sum fun a _ ↦ le_supVal g₀ a
      _ = (A.card : ℝ) * supVal g₀ := by simp [Finset.sum_const, nsmul_eq_mul]
  calc
    ((B.1 + T).card : ℝ)⁻¹ * ∑ b ∈ B.1, f b ≤ (A.card : ℝ)⁻¹ * ((A.card : ℝ) * supVal g₀) :=
      mul_le_mul_of_nonneg_left hB_le_A (by positivity)
    _ = supVal g₀ := inv_mul_cancel_left₀ (ne_of_gt hA_pos) (supVal g₀)

/-- **Theorem 6.3** (`\label{umm}`, `banach-ruzsa-v4.tex` lines 617–648):
If `f ≥ 0`, then `M*(f) = E(f)`. -/
theorem uppermostMean_eq_expansionPseudomean_of_nonneg [DecidableEq G]
    {f : ℓ^∞(G, ℝ)} (hf : ∀ x : G, 0 ≤ f x) :
    uppermostMean f = expansionPseudomean f :=
  le_antisymm
    ((uppermostMean_le_iInf_supVal_bAverage f).trans
      (iInf_supVal_bAverage_le_expansionPseudomean_of_nonneg hf))
    (expansionPseudomean_le_uppermostMean_of_nonneg hf)

/-- **Theorem 6.3** (`\label{umm}`, `banach-ruzsa-v4.tex` lines 617–648):
If `f ≥ 0`, then `M*(f) = inf_{B ⋐ G} sup (f | B)`. -/
theorem uppermostMean_eq_iInf_supVal_bAverage_of_nonneg
    {f : ℓ^∞(G, ℝ)} (hf : ∀ x : G, 0 ≤ f x) :
    uppermostMean f = ⨅ B : {B : Finset G // B.Nonempty}, supVal (bAverage B.1 f) := by
  classical
  exact le_antisymm (uppermostMean_le_iInf_supVal_bAverage f)
    ((iInf_supVal_bAverage_le_expansionPseudomean_of_nonneg hf).trans
      (expansionPseudomean_le_uppermostMean_of_nonneg hf))

/-- **Theorem 6.3** (`\label{umm}`, `banach-ruzsa-v4.tex` lines 617–648):
If `f ≥ 0`, then `E(f) = inf_{B ⋐ G} sup (f | B)`. -/
theorem expansionPseudomean_eq_iInf_supVal_bAverage_of_nonneg [DecidableEq G]
    {f : ℓ^∞(G, ℝ)} (hf : ∀ x : G, 0 ≤ f x) :
    expansionPseudomean f = ⨅ B : {B : Finset G // B.Nonempty}, supVal (bAverage B.1 f) := by
  rw [← uppermostMean_eq_expansionPseudomean_of_nonneg hf,
    uppermostMean_eq_iInf_supVal_bAverage_of_nonneg hf]

/-- **Theorem 6.4** (`banach-ruzsa-v4.tex` lines 650–663):
For every bounded function `f : ℓ^∞(G, ℝ)`, `M*(f) = inf_{B ⋐ G} sup (f | B)`. -/
theorem uppermostMean_eq_iInf_supVal_bAverage (f : ℓ^∞(G, ℝ)) :
    uppermostMean f = ⨅ B : {B : Finset G // B.Nonempty}, supVal (bAverage B.1 f) := by
  have hf' : ∀ x : G, 0 ≤ (f + const G ‖f‖) x := fun x ↦ by
    rw [lp.coeFn_add, Pi.add_apply, const_apply]; linarith [neg_norm_le_apply f x]
  have h1 := uppermostMean_eq_iInf_supVal_bAverage_of_nonneg hf'
  rw [uppermostMean_add_const] at h1
  apply le_antisymm (uppermostMean_le_iInf_supVal_bAverage f)
  have h2 : (⨅ B : {B : Finset G // B.Nonempty}, supVal (bAverage B.1 f)) + ‖f‖ ≤
      uppermostMean f + ‖f‖ := by
    rw [h1]
    refine le_ciInf fun B ↦ ?_
    rw [bAverage_add_const B.2, supVal_add_const]
    exact add_le_add_left (ciInf_le (bddBelow_supVal_bAverage f) B) ‖f‖
  linarith

/-- **Theorem 6.4** (`banach-ruzsa-v4.tex` lines 650–663):
For every bounded function `f : ℓ^∞(G, ℝ)`, `M_*(f) = sup_{B ⋐ G} inf (f | B)`. -/
theorem lowestMean_eq_iSup_infVal_bAverage (f : ℓ^∞(G, ℝ)) :
    lowestMean f = ⨆ B : {B : Finset G // B.Nonempty}, infVal (bAverage B.1 f) := by
  apply le_antisymm
  · rw [lowestMean_apply, uppermostMean_eq_iInf_supVal_bAverage (-f), neg_le]
    refine le_ciInf fun B ↦ ?_
    rw [bAverage_neg, supVal_neg, neg_le_neg_iff]
    exact le_ciSup (bddAbove_infVal_bAverage f) B
  · exact ciSup_le fun B ↦ le_lowestMean_of_isConvexTranslateComb
      (isConvexTranslateComb_bAverage B.2 f)

/-! ### Section 7: The expansion pseudomean for general functions -/

/-- **Theorem 7.1** (`banach-ruzsa-v4.tex` lines 749–776):
For every bounded function `f : ℓ^∞(G, ℝ)`, `E(f) = min {sup f, M*(f^+)}`. -/
theorem expansionPseudomean_eq_min [DecidableEq G] (f : ℓ^∞(G, ℝ)) :
    expansionPseudomean f = min (supVal f) (uppermostMean (posPart f)) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · rw [expansionPseudomean_def]
      let T₀ : {T : Finset G // T.Nonempty} := ⟨{0}, Finset.singleton_nonempty 0⟩
      refine (ciInf_le (bddBelow_expansionOuter f) T₀).trans (ciSup_le fun B ↦ ?_)
      have hB0 : B.1 + T₀.1 = B.1 := by ext x; simp [T₀, Finset.mem_add]
      rw [hB0]
      have hB_pos : (0 : ℝ) < (B.1.card : ℝ) := by exact_mod_cast B.2.card_pos
      calc
        (B.1.card : ℝ)⁻¹ * ∑ b ∈ B.1, f b ≤ (B.1.card : ℝ)⁻¹ * ∑ _b ∈ B.1, supVal f :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ le_supVal f b) (by positivity)
        _ = (B.1.card : ℝ)⁻¹ * ((B.1.card : ℝ) * supVal f) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ = supVal f := inv_mul_cancel_left₀ (ne_of_gt hB_pos) (supVal f)
    · rw [uppermostMean_eq_expansionPseudomean_of_nonneg (posPart_nonneg f),
        expansionPseudomean_def, expansionPseudomean_def]
      refine le_ciInf fun T ↦ (ciInf_le (bddBelow_expansionOuter f) T).trans (ciSup_le fun B ↦ ?_)
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ self_le_posPart f b)
        (by positivity)).trans (le_ciSup (bddAbove_expansionInner (posPart f) T) B)
  · rw [expansionPseudomean_def]
    refine le_ciInf fun T ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hMpos_nonneg : 0 ≤ uppermostMean (posPart f) :=
      isUpperMean_uppermostMean.nonneg_of_nonneg (posPart_nonneg f)
    rcases eq_or_lt_of_le hMpos_nonneg with hM_zero | hM_pos
    · obtain ⟨b, hb⟩ := exists_lt_of_lt_supVal (sub_lt_self (supVal f) hε)
      let B : {B : Finset G // B.Nonempty} := ⟨{b}, Finset.singleton_nonempty b⟩
      have hT_one : (1 : ℝ) ≤ ((B.1 + T.1).card : ℝ) := by exact_mod_cast (B.2.add T.2).card_pos
      have hinv_le : ((B.1 + T.1).card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT_one
      have hle_sup := le_ciSup (bddAbove_expansionInner f T) B
      have hsum_B : ∑ x ∈ B.1, f x = f b := Finset.sum_singleton f b
      rw [hsum_B] at hle_sup
      rw [← hM_zero]
      rcases le_total 0 (f b) with hfb | hfb
      · have hpos : 0 ≤ ((B.1 + T.1).card : ℝ)⁻¹ * f b := by positivity
        linarith [min_le_right (supVal f) 0]
      · have hfb_le : f b ≤ ((B.1 + T.1).card : ℝ)⁻¹ * f b := by
          calc
            f b = 1 * f b := (one_mul _).symm
            _ ≤ ((B.1 + T.1).card : ℝ)⁻¹ * f b := mul_le_mul_of_nonpos_right hinv_le hfb
        linarith [min_le_left (supVal f) 0]
    · let ε' : ℝ := min (ε / 2) (uppermostMean (posPart f) / 2)
      have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos hM_pos)
      have hε'_lt_M : ε' < uppermostMean (posPart f) :=
        (min_le_right _ _).trans_lt (half_lt_self hM_pos)
      have hε'_le_ε : ε' ≤ ε := (min_le_left _ _).trans (half_le_self hε.le)
      have hM_le_sup : uppermostMean (posPart f) ≤
          ⨆ B' : {B : Finset G // B.Nonempty},
            ((B'.1 + T.1).card : ℝ)⁻¹ * ∑ b ∈ B'.1, posPart f b := by
        rw [uppermostMean_eq_expansionPseudomean_of_nonneg (posPart_nonneg f),
          expansionPseudomean_def]
        exact ciInf_le (bddBelow_expansionOuter (posPart f)) T
      obtain ⟨B', hB'⟩ := (lt_ciSup_iff (bddAbove_expansionInner (posPart f) T)).mp
        ((sub_lt_self (uppermostMean (posPart f)) hε'_pos).trans_le hM_le_sup)
      dsimp at hB'
      let B : Finset G := B'.1.filter fun b ↦ 0 < f b
      have hsum_eq : (∑ b ∈ B'.1, posPart f b) = ∑ b ∈ B, f b := by
        dsimp [B]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [posPart_apply]
        by_cases h : 0 < f b
        · rw [ite_eq_left_iff.mpr fun hne ↦ (hne h).elim, max_eq_left h.le]
        · rw [ite_eq_right_iff.mpr fun hpos ↦ (h hpos).elim, max_eq_right (not_lt.mp h)]
      rw [hsum_eq] at hB'
      have hsum_pos : 0 < ∑ b ∈ B, f b := by
        have h1 : 0 < ((B'.1 + T.1).card : ℝ)⁻¹ * ∑ b ∈ B, f b :=
          (sub_pos.mpr hε'_lt_M).trans hB'
        have hcard_pos : (0 : ℝ) < ((B'.1 + T.1).card : ℝ) := by
          exact_mod_cast (B'.2.add T.2).card_pos
        exact (mul_pos_iff_of_pos_left (inv_pos.mpr hcard_pos)).mp h1
      have hB_ne : B.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsum_pos
        exact lt_irrefl 0 hsum_pos
      have hBT_le : ((B + T.1).card : ℝ) ≤ ((B'.1 + T.1).card : ℝ) := by
        exact_mod_cast Finset.card_le_card
          (Finset.add_subset_add (Finset.filter_subset _ B'.1) Subset.rfl)
      have hBT_pos : (0 : ℝ) < ((B + T.1).card : ℝ) := by exact_mod_cast (hB_ne.add T.2).card_pos
      have hquot_le : ((B'.1 + T.1).card : ℝ)⁻¹ * ∑ b ∈ B, f b ≤
          ((B + T.1).card : ℝ)⁻¹ * ∑ b ∈ B, f b :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hBT_pos hBT_le) hsum_pos.le
      have hle_sup := le_ciSup (bddAbove_expansionInner f T) ⟨B, hB_ne⟩
      dsimp at hle_sup
      linarith [min_le_right (supVal f) (uppermostMean (posPart f))]

end Papers.arxiv_2511_18064
