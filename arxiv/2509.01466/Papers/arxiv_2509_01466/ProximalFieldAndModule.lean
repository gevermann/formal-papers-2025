module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maram Almahariq, "Proximal and Descriptive Topological Rings: Structure and Properties",
arXiv:2509.01466 (arXiv:2509.01466v1), https://arxiv.org/abs/2509.01466v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2509_01466.ProximalRing
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Proximal Fields and Proximal Modules

Formalization of Subsection 3.1 (Definitions 6–7, Example 2 on $\mathbb{R}$ with compiled-source
discrepancy counterexamples and positive repairs, Lemma 3, and Proposition 6) of Maram Almahariq,
*Proximal and Descriptive Topological Rings: Structure and Properties*, `arXiv:2509.01466v1`
(`main.tex`).

## Main declarations

- `Papers.arxiv_2509_01466.IsProximalField`: proximal field structure
  (`Definition 6`), requiring a proximal ring structure on a field $R$ together with proximal
  continuity of multiplicative inversion on $R^* = \{x \in R \mid x \neq 0\}$.
- `Papers.arxiv_2509_01466.isProximalField_indiscrete`,
  `Papers.arxiv_2509_01466.isProximalField_indiscrete_real`,
  `Papers.arxiv_2509_01466.isProximalField_discrete_of_finite`: canonical proximal field
  instances.
- `Papers.arxiv_2509_01466.euclProximityReal`,
  `Papers.arxiv_2509_01466.not_isProximalContinuous_add_euclProximityReal`,
  `Papers.arxiv_2509_01466.not_isProximalAddGroup_euclProximityReal`,
  `Papers.arxiv_2509_01466.isProximalContinuous_add_metricProd_euclProximityReal`,
  `Papers.arxiv_2509_01466.prod_euclProximityReal_ne_metricProd`,
  `Papers.arxiv_2509_01466.not_isProximalContinuous_mul_euclProximityReal`,
  `Papers.arxiv_2509_01466.not_isProximalContinuous_mul_metricProd_euclProximityReal`,
  `Papers.arxiv_2509_01466.not_isProximalRing_euclProximityReal`,
  `Papers.arxiv_2509_01466.disjoint_and_iInf_edist_eq_zero_invCounter`,
  `Papers.arxiv_2509_01466.not_isProximalContinuous_inv_euclProximityReal`,
  `Papers.arxiv_2509_01466.not_isProximalField_euclProximityReal`,
  `Papers.arxiv_2509_01466.isProximalContinuous_neg_euclProximityReal`,
  `Papers.arxiv_2509_01466.isProximalContinuous_inv_boundedBelow_euclProximityReal`: complete
  analysis of `Example 2` ($\mathbb{R}$ with Euclidean metric proximity), showing that under the
  Leader product proximity both addition and multiplication fail proximal continuity, that under
  the product metric proximity addition is proximally continuous while multiplication still fails,
  and that inversion fails on $\mathbb{R}^*$ while negation is proximally continuous and inversion
  is proximally continuous on subsets bounded away from $0$.
- `Papers.arxiv_2509_01466.IsProximalModule`,
  `Papers.arxiv_2509_01466.isProximalModule_indiscrete`,
  `Papers.arxiv_2509_01466.isProximalModule_discrete_of_finite`: proximal $R$-module structure
  (`Definition 7`) and canonical instances.
- `Papers.arxiv_2509_01466.IsProximalModule.isProximalContinuous_smulRight`,
  `Papers.arxiv_2509_01466.IsProximalModule.isProximalContinuous_smulLeft`,
  `Papers.arxiv_2509_01466.IsProximalModule.isProximalHomeomorph_smulLeft`: proximal continuity
  and proximal homeomorphism of module scalar multiplications (`Lemma 3`).
- `Papers.arxiv_2509_01466.IsProximalModule.pi`: direct product of proximal $R$-modules
  (`Proposition 6`).

## Source correspondence

- `main.tex` (`arXiv:2509.01466v1`):
  - Subsection 3.1, Definition 6 (`lines 372–377`): `IsProximalField`,
    `IsProximalField.isProximalHomeomorph_invSubtype`.
  - Subsection 3.1, Example 2 (`lines 378–389`): `euclProximityReal`,
    `isProximalField_indiscrete_real`, `isProximalField_discrete_of_finite`,
    `not_isProximalContinuous_add_euclProximityReal`, `not_isProximalAddGroup_euclProximityReal`,
    `isProximalContinuous_add_metricProd_euclProximityReal`, `prod_euclProximityReal_ne_metricProd`,
    `not_isProximalContinuous_mul_euclProximityReal`,
    `not_isProximalContinuous_mul_metricProd_euclProximityReal`,
    `not_isProximalRing_euclProximityReal`, `disjoint_and_iInf_edist_eq_zero_invCounter`,
    `not_isProximalContinuous_inv_euclProximityReal`, `not_isProximalField_euclProximityReal`,
    `isProximalContinuous_neg_euclProximityReal`,
    `isProximalContinuous_inv_boundedBelow_euclProximityReal`.
  - Subsection 3.1, Definition 7 (`lines 390–401`): `IsProximalModule`,
    `IsProximalRing.toIsProximalModule_self`, `isProximalModule_indiscrete`,
    `isProximalModule_discrete_of_finite`.
  - Subsection 3.1, Lemma 3 (`lines 405–418`): `IsProximalModule.isProximalContinuous_smulRight`,
    `IsProximalModule.isProximalContinuous_smulLeft`,
    `IsProximalModule.isProximalHomeomorph_smulLeft`.
  - Subsection 3.1, Proposition 6 (`lines 419–425`): `IsProximalModule.pi`.

## Formalization Notes

- Example 2 (`lines 378–389`) asserts that $(\mathbb{R}, +, \cdot, \zeta)$ with the Euclidean
  metric proximity $\mathcal{W}\,\zeta\,\mathcal{K} \iff D(\mathcal{W}, \mathcal{K}) = 0$ is a
  proximal field. Under the Leader product proximity on $\mathbb{R} \times \mathbb{R}$, both
  addition and multiplication fail proximal continuity; even under the strictly finer product
  metric proximity on $\mathbb{R} \times \mathbb{R}$ (for which addition is proximally continuous),
  multiplication $\mathbb{R} \times \mathbb{R} \to \mathbb{R}$ still fails proximal continuity.
  Inversion $\mathbb{R}^* \to \mathbb{R}^*$ also fails proximal continuity for the subspace
  Euclidean proximity, and the intermediate claim $D(\mathcal{W}, \mathcal{K}) = 0 \implies
  \exists \mathfrak{w} \in \mathcal{W}, \mathfrak{k} \in \mathcal{K}, |\mathfrak{w} - \mathfrak{k}|
  = 0$ fails for disjoint asymptotic sets. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2509_01466

open Set CechProximity
open scoped ENNReal

/-! ### Proximal fields (Subsection 3.1, Definition 6) -/

section ProximalField

/-- Multiplicative inversion `w ↦ w⁻¹` on the subtype `{x : R // x ≠ 0}` of nonzero elements. -/
def invSubtype (R : Type*) [Field R] (w : {x : R // x ≠ 0}) : {x : R // x ≠ 0} :=
  ⟨w.1⁻¹, inv_ne_zero w.2⟩

/-- Definitional unfolding of `invSubtype`. -/
lemma invSubtype_def (R : Type*) [Field R] :
    invSubtype R = fun w : {x : R // x ≠ 0} ↦ ⟨w.1⁻¹, inv_ne_zero w.2⟩ := by rfl

/-- Evaluation of `invSubtype`. -/
@[simp]
lemma invSubtype_apply {R : Type*} [Field R] (w : {x : R // x ≠ 0}) :
    (invSubtype R w).1 = w.1⁻¹ := by rfl

/-- `invSubtype` is an involution on `{x : R // x ≠ 0}`. -/
@[simp]
lemma invSubtype_invSubtype {R : Type*} [Field R] (w : {x : R // x ≠ 0}) :
    invSubtype R (invSubtype R w) = w := by
  ext
  simp

/-- A field `(R, +, *)` equipped with a Čech proximity `ζ` is a **proximal field** if `(R, ζ)` is
a proximal ring and multiplicative inversion `invSubtype R` is proximally continuous with respect
to the subspace proximity `ζ.comap Subtype.val` on `{x : R // x ≠ 0}`. -/
def IsProximalField {R : Type*} [Field R] (ζ : CechProximity R) : Prop :=
  IsProximalRing ζ ∧
    (ζ.comap (Subtype.val : {x : R // x ≠ 0} → R)).IsProximalContinuous
      (ζ.comap (Subtype.val : {x : R // x ≠ 0} → R)) (invSubtype R)

/-- Definitional unfolding of `IsProximalField`. -/
lemma isProximalField_def {R : Type*} [Field R] (ζ : CechProximity R) :
    IsProximalField ζ =
      (IsProximalRing ζ ∧
        (ζ.comap (Subtype.val : {x : R // x ≠ 0} → R)).IsProximalContinuous
          (ζ.comap (Subtype.val : {x : R // x ≠ 0} → R)) (invSubtype R)) := by rfl

/-- Characterization of `IsProximalField`. -/
@[simp, grind =]
lemma isProximalField_iff {R : Type*} [Field R] {ζ : CechProximity R} :
    IsProximalField ζ ↔
      IsProximalRing ζ ∧
        (ζ.comap (Subtype.val : {x : R // x ≠ 0} → R)).IsProximalContinuous
          (ζ.comap (Subtype.val : {x : R // x ≠ 0} → R)) (invSubtype R) := by rfl

/-- Every proximal field is a proximal ring. -/
lemma IsProximalField.toIsProximalRing {R : Type*} [Field R] {ζ : CechProximity R}
    (hF : IsProximalField ζ) :
    IsProximalRing ζ := hF.1

/-- Inversion on nonzero elements of a proximal field is proximally continuous. -/
lemma IsProximalField.isProximalContinuous_invSubtype {R : Type*} [Field R] {ζ : CechProximity R}
    (hF : IsProximalField ζ) :
    (ζ.comap (Subtype.val : {x : R // x ≠ 0} → R)).IsProximalContinuous
      (ζ.comap (Subtype.val : {x : R // x ≠ 0} → R)) (invSubtype R) := hF.2

/-- Inversion on nonzero elements of a proximal field is a proximal homeomorphism. -/
theorem IsProximalField.isProximalHomeomorph_invSubtype {R : Type*} [Field R] {ζ : CechProximity R}
    (hF : IsProximalField ζ) :
    (ζ.comap (Subtype.val : {x : R // x ≠ 0} → R)).IsProximalHomeomorph
      (ζ.comap (Subtype.val : {x : R // x ≠ 0} → R)) (invSubtype R) :=
  ⟨hF.isProximalContinuous_invSubtype, invSubtype R, invSubtype_invSubtype, invSubtype_invSubtype,
    hF.isProximalContinuous_invSubtype⟩

/-- Every field equipped with the indiscrete Čech proximity is a proximal field. -/
theorem isProximalField_indiscrete (R : Type*) [Field R] :
    IsProximalField (indiscrete R) := by
  refine ⟨isProximalRing_indiscrete R, fun A B hAB ↦ ?_⟩
  rw [rel_comap_iff, rel_indiscrete_iff] at hAB ⊢
  obtain ⟨⟨_, a, ha, rfl⟩, ⟨_, b, hb, rfl⟩⟩ := hAB
  exact ⟨⟨(invSubtype R a).1, invSubtype R a, ⟨a, ha, rfl⟩, rfl⟩,
    ⟨(invSubtype R b).1, invSubtype R b, ⟨b, hb, rfl⟩, rfl⟩⟩

/-- `(ℝ, +, ·)` equipped with the indiscrete Čech proximity is a proximal field. -/
theorem isProximalField_indiscrete_real : IsProximalField (indiscrete ℝ) :=
  isProximalField_indiscrete ℝ

/-- Every finite field equipped with the discrete Čech proximity is a proximal field. -/
theorem isProximalField_discrete_of_finite (R : Type*) [Field R] [Finite R] :
    IsProximalField (discrete R) := by
  refine ⟨isProximalRing_discrete_of_finite R, fun A B hAB ↦ ?_⟩
  rw [rel_comap_iff, rel_discrete_iff] at hAB ⊢
  obtain ⟨x, ⟨a, ha, hax⟩, ⟨b, hb, hbx⟩⟩ := hAB
  have hab : a = b := Subtype.ext (hax.trans hbx.symm)
  subst hab
  exact ⟨(invSubtype R a).1, ⟨invSubtype R a, ⟨a, ha, rfl⟩, rfl⟩,
    ⟨invSubtype R a, ⟨a, hb, rfl⟩, rfl⟩⟩

end ProximalField

/-! ### Analysis of Example 2 on `ℝ` with Euclidean metric proximity (Subsection 3.1, Example 2) -/

section ExampleTwo

/-- The Euclidean metric Čech proximity on `ℝ`, where `W` and `K` are proximal iff the infimum
extended distance between `W` and `K` is zero. -/
noncomputable def euclProximityReal : CechProximity ℝ :=
  (EfremovicProximity.ofPseudoEMetricSpace ℝ).toCechProximity

/-- Definitional unfolding of `euclProximityReal`. -/
lemma euclProximityReal_def :
    euclProximityReal = (EfremovicProximity.ofPseudoEMetricSpace ℝ).toCechProximity := by rfl

/-- Relation characterization of `euclProximityReal`. -/
@[simp, grind =]
lemma rel_euclProximityReal_iff {W K : Set ℝ} :
    euclProximityReal.Rel W K ↔ (⨅ x ∈ W, ⨅ y ∈ K, edist x y) = 0 :=
  (EfremovicProximity.rel_toCechProximity_iff).trans
    EfremovicProximity.rel_ofPseudoEMetricSpace_iff

private noncomputable def addCounterA : Set (ℝ × ℝ) :=
  range fun n : ℕ ↦ ((n : ℝ), -(n : ℝ))

private noncomputable def addCounterB : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ n m : ℕ, n ≠ m ∧ p = ((n : ℝ), -(m : ℝ))}

private lemma rel_prod_addCounterA_addCounterB :
    (euclProximityReal.prod euclProximityReal).Rel addCounterA addCounterB := by
  rw [rel_prod_iff]
  intro s t hs ht
  have hex : ∀ n : ℕ, ∃ u : ↑s, ((n : ℝ), -(n : ℝ)) ∈ u.1 := by
    intro n
    obtain ⟨u, hu, hpu⟩ := mem_iUnion₂.mp (hs ⟨n, rfl⟩)
    exact ⟨⟨u, hu⟩, hpu⟩
  choose f hf using hex
  obtain ⟨u, hinf⟩ := Finite.exists_infinite_fiber f
  obtain ⟨n₀, hn₀⟩ := (Set.infinite_coe_iff.mp hinf).nonempty
  obtain ⟨m, hm, hn₀_lt_m⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt n₀
  have hn₀m : n₀ ≠ m := Nat.ne_of_lt hn₀_lt_m
  have hBmem : ((n₀ : ℝ), -(m : ℝ)) ∈ addCounterB := ⟨n₀, m, hn₀m, rfl⟩
  obtain ⟨v, hv, hpv⟩ := mem_iUnion₂.mp (ht hBmem)
  have hn₀u : ((n₀ : ℝ), -(n₀ : ℝ)) ∈ u.1 := by
    have heq : f n₀ = u := hn₀
    simpa [heq] using hf n₀
  have hmu : ((m : ℝ), -(m : ℝ)) ∈ u.1 := by
    have heq : f m = u := hm
    simpa [heq] using hf m
  refine ⟨u.1, u.2, v, hv, ?_, ?_⟩
  · exact rel_of_inter_nonempty
      ⟨(n₀ : ℝ), ⟨((n₀ : ℝ), -(n₀ : ℝ)), hn₀u, rfl⟩, ⟨((n₀ : ℝ), -(m : ℝ)), hpv, rfl⟩⟩
  · exact rel_of_inter_nonempty
      ⟨-(m : ℝ), ⟨((m : ℝ), -(m : ℝ)), hmu, rfl⟩, ⟨((n₀ : ℝ), -(m : ℝ)), hpv, rfl⟩⟩

/-- Addition `(x, y) ↦ x + y` on `ℝ × ℝ` is not proximally continuous with respect to the Leader
product proximity `euclProximityReal.prod euclProximityReal` and `euclProximityReal`, witnessed by
`A = {(n, -n)}` and `B = {(n, -m) | n ≠ m}`. -/
theorem not_isProximalContinuous_add_euclProximityReal :
    ¬ (euclProximityReal.prod euclProximityReal).IsProximalContinuous
      euclProximityReal (fun p : ℝ × ℝ ↦ p.1 + p.2) := by
  intro hadd
  have hrel := hadd rel_prod_addCounterA_addCounterB
  rw [rel_euclProximityReal_iff] at hrel
  have hge_one : (1 : ℝ≥0∞) ≤
      ⨅ x ∈ (fun p : ℝ × ℝ ↦ p.1 + p.2) '' addCounterA,
        ⨅ y ∈ (fun p : ℝ × ℝ ↦ p.1 + p.2) '' addCounterB, edist x y := by
    refine le_iInf₂ fun x hx ↦ le_iInf₂ fun y hy ↦ ?_
    obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := hx
    obtain ⟨_, ⟨n, m, hnm, rfl⟩, rfl⟩ := hy
    dsimp only
    rw [add_neg_cancel, edist_dist, Real.dist_eq, zero_sub, abs_neg, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hcast : (n : ℝ) + -(m : ℝ) = (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) := by
      push_cast
      ring
    rw [hcast, ← Int.cast_abs]
    have hne_int : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
    have habs : (1 : ℤ) ≤ |(n : ℤ) - (m : ℤ)| := Int.one_le_abs hne_int
    exact_mod_cast habs
  rw [hrel] at hge_one
  norm_num at hge_one

/-- `(ℝ, +)` equipped with the Euclidean metric proximity is not a proximal additive group with
respect to the Leader product proximity. -/
theorem not_isProximalAddGroup_euclProximityReal :
    ¬ IsProximalAddGroup euclProximityReal :=
  fun hG ↦ not_isProximalContinuous_add_euclProximityReal hG.isProximalContinuous_add

/-- Addition `(x, y) ↦ x + y` on `ℝ × ℝ` is proximally continuous when `ℝ × ℝ` carries the product
metric proximity `EfremovicProximity.ofPseudoEMetricSpace (ℝ × ℝ)`. -/
theorem isProximalContinuous_add_metricProd_euclProximityReal :
    (EfremovicProximity.ofPseudoEMetricSpace (ℝ × ℝ)).toCechProximity.IsProximalContinuous
      euclProximityReal (fun p : ℝ × ℝ ↦ p.1 + p.2) := by
  intro A B hAB
  rw [EfremovicProximity.rel_toCechProximity_iff,
    EfremovicProximity.rel_ofPseudoEMetricSpace_iff] at hAB
  rw [rel_euclProximityReal_iff, ← nonpos_iff_eq_zero]
  refine le_of_not_gt fun hpos ↦ ?_
  obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt (ne_of_gt hpos)
  have hN_ne : N ≠ 0 := by
    rintro rfl
    simp at hN
  have h2N_pos : (0 : ℝ≥0∞) < ((2 * N : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_pos]
    exact ENNReal.natCast_ne_top _
  have hlt : (⨅ p ∈ A, ⨅ q ∈ B, edist p q) < ((2 * N : ℕ) : ℝ≥0∞)⁻¹ :=
    hAB.symm ▸ h2N_pos
  simp only [iInf_lt_iff, exists_prop] at hlt
  obtain ⟨p, hp, q, hq, hpq⟩ := hlt
  have hed_add : edist (p.1 + p.2) (q.1 + q.2) ≤ edist p q + edist p q := by
    calc edist (p.1 + p.2) (q.1 + q.2)
        ≤ edist p.1 q.1 + edist p.2 q.2 := by
            rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
            apply ENNReal.ofReal_le_ofReal
            rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
            have hsub : p.1 + p.2 - (q.1 + q.2) = (p.1 - q.1) + (p.2 - q.2) := by ring
            rw [hsub]
            exact abs_add_le (p.1 - q.1) (p.2 - q.2)
      _ ≤ edist p q + edist p q := by
            rw [Prod.edist_eq]
            exact add_le_add le_sup_left le_sup_right
  have hsum_eq : ((2 * N : ℕ) : ℝ≥0∞)⁻¹ + ((2 * N : ℕ) : ℝ≥0∞)⁻¹ = ((N : ℝ≥0∞))⁻¹ := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN_ne)
    have h2N_rpos : (0 : ℝ) < (2 * N : ℕ) := by positivity
    rw [← ENNReal.ofReal_natCast (2 * N), ← ENNReal.ofReal_inv_of_pos h2N_rpos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr h2N_rpos.le) (inv_nonneg.mpr h2N_rpos.le),
      ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_inv_of_pos hN_pos]
    congr 1
    push_cast
    field_simp
    ring
  have hinf_le : (⨅ x ∈ (fun p : ℝ × ℝ ↦ p.1 + p.2) '' A,
      ⨅ y ∈ (fun p : ℝ × ℝ ↦ p.1 + p.2) '' B, edist x y) ≤ edist (p.1 + p.2) (q.1 + q.2) :=
    le_trans (biInf_le _ ⟨p, hp, rfl⟩) (biInf_le _ ⟨q, hq, rfl⟩)
  have hbound : edist (p.1 + p.2) (q.1 + q.2) ≤ ((N : ℝ≥0∞))⁻¹ :=
    hed_add.trans ((add_le_add hpq.le hpq.le).trans hsum_eq.le)
  exact not_lt_of_ge (hinf_le.trans hbound) hN

/-- The Leader product proximity `euclProximityReal.prod euclProximityReal` on `ℝ × ℝ` differs from
the product metric proximity `EfremovicProximity.ofPseudoEMetricSpace (ℝ × ℝ)`. -/
theorem prod_euclProximityReal_ne_metricProd :
    euclProximityReal.prod euclProximityReal ≠
      (EfremovicProximity.ofPseudoEMetricSpace (ℝ × ℝ)).toCechProximity := fun h ↦
  not_isProximalContinuous_add_euclProximityReal
    (h ▸ isProximalContinuous_add_metricProd_euclProximityReal)

private noncomputable def mulCounterA : Set (ℝ × ℝ) :=
  range fun n : ℕ ↦ ((n : ℝ) + 1, 0)

private noncomputable def mulCounterB : Set (ℝ × ℝ) :=
  range fun n : ℕ ↦ ((n : ℝ) + 1, 1 / ((n : ℝ) + 1))

private lemma image_mul_mulCounterA :
    (fun p : ℝ × ℝ ↦ p.1 * p.2) '' mulCounterA = {0} := by
  ext x
  simp [mulCounterA, eq_comm]

private lemma image_mul_mulCounterB :
    (fun p : ℝ × ℝ ↦ p.1 * p.2) '' mulCounterB = {1} := by
  ext x
  simp only [mulCounterB, mem_image, mem_range, exists_exists_eq_and, mem_singleton_iff]
  constructor
  · rintro ⟨n, rfl⟩
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    exact mul_one_div_cancel hn
  · rintro rfl
    refine ⟨0, ?_⟩
    norm_num

private lemma rel_prod_mulCounterA_mulCounterB :
    (euclProximityReal.prod euclProximityReal).Rel mulCounterA mulCounterB := by
  rw [rel_prod_iff]
  intro s t hs ht
  have hex : ∀ n : ℕ, ∃ uv : ↑(s ×ˢ t),
      ((n : ℝ) + 1, (0 : ℝ)) ∈ uv.1.1 ∧
        ((n : ℝ) + 1, 1 / ((n : ℝ) + 1)) ∈ uv.1.2 := by
    intro n
    obtain ⟨u, hu, hpu⟩ := mem_iUnion₂.mp (hs ⟨n, rfl⟩)
    obtain ⟨v, hv, hpv⟩ := mem_iUnion₂.mp (ht ⟨n, rfl⟩)
    exact ⟨⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩⟩, hpu, hpv⟩
  choose f hf using hex
  obtain ⟨uv, hinf⟩ := Finite.exists_infinite_fiber f
  obtain ⟨n₀, hn₀⟩ := hinf.nonempty
  have huv_eq : ∀ n ∈ f ⁻¹' {uv}, f n = uv := fun n hn ↦ hn
  have hu_mem : uv.1.1 ∈ s := (Finset.mem_product.mp uv.2).1
  have hv_mem : uv.1.2 ∈ t := (Finset.mem_product.mp uv.2).2
  refine ⟨uv.1.1, hu_mem, uv.1.2, hv_mem, ?_, ?_⟩
  · apply rel_of_inter_nonempty
    refine ⟨(n₀ : ℝ) + 1, ?_, ?_⟩
    · refine ⟨((n₀ : ℝ) + 1, 0), ?_, rfl⟩
      simpa [huv_eq n₀ hn₀] using (hf n₀).1
    · refine ⟨((n₀ : ℝ) + 1, 1 / ((n₀ : ℝ) + 1)), ?_, rfl⟩
      simpa [huv_eq n₀ hn₀] using (hf n₀).2
  · rw [rel_euclProximityReal_iff, ← nonpos_iff_eq_zero]
    refine le_of_not_gt fun hpos ↦ ?_
    obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt (ne_of_gt hpos)
    obtain ⟨n, hn_mem, hn_gt⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt N
    have h0u : (0 : ℝ) ∈ Prod.snd '' uv.1.1 :=
      ⟨((n : ℝ) + 1, 0), by simpa [huv_eq n hn_mem] using (hf n).1, rfl⟩
    have h1v : (1 / ((n : ℝ) + 1) : ℝ) ∈ Prod.snd '' uv.1.2 :=
      ⟨((n : ℝ) + 1, 1 / ((n : ℝ) + 1)),
        by simpa [huv_eq n hn_mem] using (hf n).2, rfl⟩
    have hle : (⨅ x ∈ Prod.snd '' uv.1.1, ⨅ y ∈ Prod.snd '' uv.1.2, edist x y) ≤
        edist (0 : ℝ) (1 / ((n : ℝ) + 1)) :=
      (biInf_le _ h0u).trans (biInf_le _ h1v)
    have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hedist : edist (0 : ℝ) (1 / ((n : ℝ) + 1)) =
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (one_div_pos.mpr hpos_n)]
    have hlt_inv : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ((N : ℝ≥0∞))⁻¹ := by
      have hN0 : N ≠ 0 := by
        rintro rfl
        simp at hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hle_real : 1 / ((n : ℝ) + 1) ≤ 1 / (N : ℝ) := by
        apply one_div_le_one_div_of_le hN_pos
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt hn_gt)
        linarith
      calc ENNReal.ofReal (1 / ((n : ℝ) + 1))
          ≤ ENNReal.ofReal (1 / (N : ℝ)) := ENNReal.ofReal_le_ofReal hle_real
        _ = ((N : ℝ≥0∞))⁻¹ := by
            rw [one_div, ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_natCast]
    exact not_lt_of_ge (hle.trans (hedist ▸ hlt_inv)) hN

/-- Multiplication `(x, y) ↦ x * y` on `ℝ × ℝ` is not proximally continuous with respect to
`euclProximityReal.prod euclProximityReal` and `euclProximityReal`, witnessed by `A = {(n + 1, 0)}`
and `B = {(n + 1, 1 / (n + 1))}`. -/
theorem not_isProximalContinuous_mul_euclProximityReal :
    ¬ (euclProximityReal.prod euclProximityReal).IsProximalContinuous
      euclProximityReal (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
  intro hmul
  have hrel := hmul rel_prod_mulCounterA_mulCounterB
  rw [rel_euclProximityReal_iff, image_mul_mulCounterA, image_mul_mulCounterB,
    iInf_singleton, iInf_singleton, edist_dist, Real.dist_eq] at hrel
  norm_num at hrel

/-- Multiplication `(x, y) ↦ x * y` on `ℝ × ℝ` is also not proximally continuous with respect to
the product metric proximity `EfremovicProximity.ofPseudoEMetricSpace (ℝ × ℝ)` and
`euclProximityReal`, witnessed by `A = {(n + 1, 0)}` and `B = {(n + 1, 1 / (n + 1))}`. -/
theorem not_isProximalContinuous_mul_metricProd_euclProximityReal :
    ¬ (EfremovicProximity.ofPseudoEMetricSpace (ℝ × ℝ)).toCechProximity.IsProximalContinuous
      euclProximityReal (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
  intro hmul
  have hrel : (EfremovicProximity.ofPseudoEMetricSpace (ℝ × ℝ)).toCechProximity.Rel
      mulCounterA mulCounterB := by
    rw [EfremovicProximity.rel_toCechProximity_iff,
      EfremovicProximity.rel_ofPseudoEMetricSpace_iff, ← nonpos_iff_eq_zero]
    refine le_of_not_gt fun hpos ↦ ?_
    obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt (ne_of_gt hpos)
    have hN_ne : N ≠ 0 := by
      rintro rfl
      simp at hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN_ne)
    have hA : (((N : ℝ) + 1), (0 : ℝ)) ∈ mulCounterA := ⟨N, rfl⟩
    have hB : (((N : ℝ) + 1), 1 / ((N : ℝ) + 1)) ∈ mulCounterB := ⟨N, rfl⟩
    have hle : (⨅ p ∈ mulCounterA, ⨅ q ∈ mulCounterB, edist p q) ≤
        edist (((N : ℝ) + 1), (0 : ℝ)) (((N : ℝ) + 1), 1 / ((N : ℝ) + 1)) :=
      (biInf_le _ hA).trans (biInf_le _ hB)
    have hed : edist (((N : ℝ) + 1), (0 : ℝ)) (((N : ℝ) + 1), 1 / ((N : ℝ) + 1)) ≤
        ((N : ℝ≥0∞))⁻¹ := by
      rw [Prod.edist_eq, edist_self, max_eq_right zero_le, edist_dist, Real.dist_eq,
        zero_sub, abs_neg, abs_of_pos (one_div_pos.mpr (by positivity))]
      have hle_real : 1 / ((N : ℝ) + 1) ≤ 1 / (N : ℝ) :=
        one_div_le_one_div_of_le hN_pos (by linarith)
      calc ENNReal.ofReal (1 / ((N : ℝ) + 1))
          ≤ ENNReal.ofReal (1 / (N : ℝ)) := ENNReal.ofReal_le_ofReal hle_real
        _ = ((N : ℝ≥0∞))⁻¹ := by
            rw [one_div, ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_natCast]
    exact not_lt_of_ge (hle.trans hed) hN
  have himg := hmul hrel
  rw [rel_euclProximityReal_iff, image_mul_mulCounterA, image_mul_mulCounterB,
    iInf_singleton, iInf_singleton, edist_dist, Real.dist_eq] at himg
  norm_num at himg

/-- `(ℝ, +, ·)` with the Euclidean metric proximity is not a proximal ring. -/
theorem not_isProximalRing_euclProximityReal :
    ¬ IsProximalRing euclProximityReal :=
  fun hR ↦ not_isProximalContinuous_mul_euclProximityReal hR.isProximalContinuous_mul

/-- First asymptotic sequence `{1 / (2(n + 1))}` in `ℝ*` for the inversion counterexample. -/
noncomputable def invCounterW : Set {x : ℝ // x ≠ 0} :=
  range fun n : ℕ ↦
    ⟨1 / (2 * ((n : ℝ) + 1)), by positivity⟩

/-- Definitional unfolding of `invCounterW`. -/
lemma invCounterW_def :
    invCounterW = range fun n : ℕ ↦
      (⟨1 / (2 * ((n : ℝ) + 1)), by positivity⟩ : {x : ℝ // x ≠ 0}) := by rfl

/-- Second asymptotic sequence `{1 / (2(n + 1) + 1)}` in `ℝ*` for the inversion counterexample. -/
noncomputable def invCounterK : Set {x : ℝ // x ≠ 0} :=
  range fun n : ℕ ↦
    ⟨1 / (2 * ((n : ℝ) + 1) + 1), by positivity⟩

/-- Definitional unfolding of `invCounterK`. -/
lemma invCounterK_def :
    invCounterK = range fun n : ℕ ↦
      (⟨1 / (2 * ((n : ℝ) + 1) + 1), by positivity⟩ : {x : ℝ // x ≠ 0}) := by rfl

/-- The asymptotic sets `W = {1 / (2(n + 1))}` and `K = {1 / (2(n + 1) + 1)}` in `ℝ*` are
disjoint yet satisfy `⨅ x ∈ W, ⨅ y ∈ K, edist x y = 0`. -/
theorem disjoint_and_iInf_edist_eq_zero_invCounter :
    Disjoint (Subtype.val '' invCounterW) (Subtype.val '' invCounterK) ∧
      (⨅ x ∈ Subtype.val '' invCounterW, ⨅ y ∈ Subtype.val '' invCounterK, edist x y) = 0 := by
  refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
  · rintro x ⟨_, ⟨n, rfl⟩, rfl⟩ ⟨_, ⟨m, rfl⟩, hEq⟩
    have hn : (2 * ((n : ℝ) + 1)) ≠ 0 := by positivity
    have hm : (2 * ((m : ℝ) + 1) + 1) ≠ 0 := by positivity
    have hcross : 2 * ((m : ℝ) + 1) + 1 = 2 * ((n : ℝ) + 1) := by
      have := congrArg Inv.inv hEq
      simpa using this
    have hint : (2 * ((m : ℤ) + 1) + 1) = 2 * ((n : ℤ) + 1) := by
      exact_mod_cast hcross
    omega
  · rw [← nonpos_iff_eq_zero]
    refine le_of_not_gt fun hpos ↦ ?_
    obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt (ne_of_gt hpos)
    have hw : (1 / (2 * ((N : ℝ) + 1)) : ℝ) ∈ Subtype.val '' invCounterW :=
      ⟨⟨1 / (2 * ((N : ℝ) + 1)), by positivity⟩, ⟨N, rfl⟩, rfl⟩
    have hk : (1 / (2 * ((N : ℝ) + 1) + 1) : ℝ) ∈ Subtype.val '' invCounterK :=
      ⟨⟨1 / (2 * ((N : ℝ) + 1) + 1), by positivity⟩, ⟨N, rfl⟩, rfl⟩
    have hle : (⨅ x ∈ Subtype.val '' invCounterW, ⨅ y ∈ Subtype.val '' invCounterK, edist x y) ≤
        edist (1 / (2 * ((N : ℝ) + 1)) : ℝ) (1 / (2 * ((N : ℝ) + 1) + 1) : ℝ) :=
      (biInf_le _ hw).trans (biInf_le _ hk)
    have ha_pos : (0 : ℝ) < 2 * ((N : ℝ) + 1) := by positivity
    have hb_pos : (0 : ℝ) < 2 * ((N : ℝ) + 1) + 1 := by positivity
    have hdiff_nonneg : 0 ≤ 1 / (2 * ((N : ℝ) + 1)) - 1 / (2 * ((N : ℝ) + 1) + 1) := by
      apply sub_nonneg.mpr
      exact one_div_le_one_div_of_le ha_pos (by linarith)
    have hdiff_le : 1 / (2 * ((N : ℝ) + 1)) - 1 / (2 * ((N : ℝ) + 1) + 1) ≤
        1 / ((N : ℝ) + 1) := by
      have h1 : 1 / (2 * ((N : ℝ) + 1)) - 1 / (2 * ((N : ℝ) + 1) + 1) ≤
          1 / (2 * ((N : ℝ) + 1)) := sub_le_self _ (one_div_nonneg.mpr hb_pos.le)
      have h2 : 1 / (2 * ((N : ℝ) + 1)) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact h1.trans h2
    have hedist : edist (1 / (2 * ((N : ℝ) + 1)) : ℝ) (1 / (2 * ((N : ℝ) + 1) + 1) : ℝ) ≤
        ((N : ℝ≥0∞))⁻¹ := by
      rw [edist_dist, Real.dist_eq, abs_of_nonneg hdiff_nonneg]
      rcases eq_or_ne N 0 with rfl | hN0
      · simp
      · have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
        have hstep : 1 / ((N : ℝ) + 1) ≤ 1 / (N : ℝ) :=
          one_div_le_one_div_of_le hNp (by linarith)
        calc ENNReal.ofReal (1 / (2 * ((N : ℝ) + 1)) - 1 / (2 * ((N : ℝ) + 1) + 1))
            ≤ ENNReal.ofReal (1 / (N : ℝ)) := ENNReal.ofReal_le_ofReal (hdiff_le.trans hstep)
          _ = ((N : ℝ≥0∞))⁻¹ := by
              rw [one_div, ENNReal.ofReal_inv_of_pos hNp, ENNReal.ofReal_natCast]
    exact not_lt_of_ge (hle.trans hedist) hN

/-- Multiplicative inversion `w ↦ w⁻¹` on `ℝ* = {x : ℝ // x ≠ 0}` is not proximally continuous
with respect to `euclProximityReal.comap Subtype.val`, witnessed by `W = {1 / (2(n + 1))}` and
`K = {1 / (2(n + 1) + 1)}`. -/
theorem not_isProximalContinuous_inv_euclProximityReal :
    ¬ (euclProximityReal.comap (Subtype.val : {x : ℝ // x ≠ 0} → ℝ)).IsProximalContinuous
      (euclProximityReal.comap (Subtype.val : {x : ℝ // x ≠ 0} → ℝ)) (invSubtype ℝ) := by
  intro hinv
  have hrel : (euclProximityReal.comap (Subtype.val : {x : ℝ // x ≠ 0} → ℝ)).Rel
      invCounterW invCounterK := by
    rw [rel_comap_iff, rel_euclProximityReal_iff]
    exact disjoint_and_iInf_edist_eq_zero_invCounter.2
  have himg := hinv hrel
  rw [rel_comap_iff, rel_euclProximityReal_iff] at himg
  have hge_one : (1 : ℝ≥0∞) ≤
      ⨅ x ∈ Subtype.val '' (invSubtype ℝ '' invCounterW),
        ⨅ y ∈ Subtype.val '' (invSubtype ℝ '' invCounterK), edist x y := by
    refine le_iInf₂ fun x hx ↦ le_iInf₂ fun y hy ↦ ?_
    obtain ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩ := hx
    obtain ⟨_, ⟨_, ⟨m, rfl⟩, rfl⟩, rfl⟩ := hy
    simp only [invSubtype_apply, one_div, inv_inv]
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hdiff : (2 * ((n : ℝ) + 1)) - (2 * ((m : ℝ) + 1) + 1) =
        ((2 * ((n : ℤ) + 1) - (2 * ((m : ℤ) + 1) + 1) : ℤ) : ℝ) := by
      push_cast
      ring
    rw [hdiff, ← Int.cast_abs]
    rcases le_or_gt 0 (2 * ((n : ℤ) + 1) - (2 * ((m : ℤ) + 1) + 1)) with hsign | hsign
    · have habs : (1 : ℤ) ≤ |2 * ((n : ℤ) + 1) - (2 * ((m : ℤ) + 1) + 1)| := by
        rw [abs_of_nonneg hsign]
        omega
      exact_mod_cast habs
    · have habs : (1 : ℤ) ≤ |2 * ((n : ℤ) + 1) - (2 * ((m : ℤ) + 1) + 1)| := by
        rw [abs_of_neg hsign]
        omega
      exact_mod_cast habs
  rw [himg] at hge_one
  norm_num at hge_one

/-- `(ℝ, +, ·)` with the Euclidean metric proximity is not a proximal field. -/
theorem not_isProximalField_euclProximityReal :
    ¬ IsProximalField euclProximityReal :=
  fun hF ↦ not_isProximalContinuous_inv_euclProximityReal hF.isProximalContinuous_invSubtype

/-- Negation `x ↦ -x` on `ℝ` is proximally continuous with respect to `euclProximityReal`. -/
theorem isProximalContinuous_neg_euclProximityReal :
    euclProximityReal.IsProximalContinuous euclProximityReal Neg.neg := by
  intro A B hAB
  rw [rel_euclProximityReal_iff, ← nonpos_iff_eq_zero] at hAB ⊢
  refine le_of_not_gt fun hpos ↦ ?_
  have hle : (⨅ x ∈ Neg.neg '' A, ⨅ y ∈ Neg.neg '' B, edist x y) ≤
      ⨅ a ∈ A, ⨅ b ∈ B, edist a b := by
    refine le_iInf₂ fun a ha ↦ le_iInf₂ fun b hb ↦ ?_
    have hed : edist (-a) (-b) = edist a b := by
      rw [edist_dist, Real.dist_eq, edist_dist, Real.dist_eq, neg_sub_neg, abs_sub_comm]
    rw [← hed]
    exact le_trans (biInf_le (fun x ↦ ⨅ y ∈ Neg.neg '' B, edist x y) ⟨a, ha, rfl⟩)
      (biInf_le (fun y ↦ edist (-a) y) ⟨b, hb, rfl⟩)
  exact not_lt_of_ge (le_trans hle hAB) hpos

/-- Multiplicative inversion `w ↦ w⁻¹` on `{x : ℝ // c ≤ |x|}` (`c > 0`) is proximally continuous
with respect to `euclProximityReal.comap Subtype.val`. -/
theorem isProximalContinuous_inv_boundedBelow_euclProximityReal {c : ℝ} (hc : 0 < c) :
    (euclProximityReal.comap (Subtype.val : {x : ℝ // c ≤ |x|} → ℝ)).IsProximalContinuous
      (euclProximityReal.comap (Subtype.val : {x : ℝ // x ≠ 0} → ℝ))
      (fun w : {x : ℝ // c ≤ |x|} ↦
        ⟨w.1⁻¹, inv_ne_zero (abs_pos.mp (lt_of_lt_of_le hc w.2))⟩) := by
  intro A B hAB
  rw [rel_comap_iff, rel_euclProximityReal_iff, ← nonpos_iff_eq_zero] at hAB ⊢
  refine le_of_not_gt fun hpos ↦ ?_
  obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt (ne_of_gt hpos)
  have hN_ne : N ≠ 0 := by
    rintro rfl
    simp at hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN_ne)
  let δ : ℝ := (N : ℝ)⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr hN_pos
  have hδ_eq : ENNReal.ofReal δ = ((N : ℝ≥0∞))⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_natCast]
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc
  have hstep_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (δ * c ^ 2) :=
    ENNReal.ofReal_pos.mpr (mul_pos hδ_pos hc2_pos)
  have hlt_step : (⨅ x ∈ Subtype.val '' A, ⨅ y ∈ Subtype.val '' B, edist x y) <
      ENNReal.ofReal (δ * c ^ 2) := lt_of_le_of_lt hAB hstep_pos
  simp only [iInf_lt_iff, exists_prop] at hlt_step
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab_ed⟩ := hlt_step
  have ha0 : a.1 ≠ 0 := abs_pos.mp (lt_of_lt_of_le hc a.2)
  have hb0 : b.1 ≠ 0 := abs_pos.mp (lt_of_lt_of_le hc b.2)
  have hab_dist : |a.1 - b.1| < δ * c ^ 2 := by
    rw [edist_dist, Real.dist_eq] at hab_ed
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hδ_pos hc2_pos)).mp hab_ed
  have hprod_ge : c ^ 2 ≤ |a.1 * b.1| := by
    rw [abs_mul, sq]
    exact mul_le_mul a.2 b.2 hc.le (abs_nonneg _)
  have hinv_diff : |a.1⁻¹ - b.1⁻¹| < δ := by
    rw [inv_sub_inv ha0 hb0, abs_div]
    calc |b.1 - a.1| / |a.1 * b.1|
        = |a.1 - b.1| / |a.1 * b.1| := by rw [abs_sub_comm]
      _ ≤ |a.1 - b.1| / c ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) hc2_pos hprod_ge
      _ < (δ * c ^ 2) / c ^ 2 := div_lt_div_of_pos_right hab_dist hc2_pos
      _ = δ := mul_div_cancel_right₀ δ (ne_of_gt hc2_pos)
  let invMap : {x : ℝ // c ≤ |x|} → {x : ℝ // x ≠ 0} := fun w ↦
    ⟨w.1⁻¹, inv_ne_zero (abs_pos.mp (lt_of_lt_of_le hc w.2))⟩
  have hinf_le : (⨅ u ∈ Subtype.val '' (invMap '' A),
      ⨅ v ∈ Subtype.val '' (invMap '' B), edist u v) ≤ edist a.1⁻¹ b.1⁻¹ :=
    le_trans (biInf_le (fun u ↦ ⨅ v ∈ Subtype.val '' (invMap '' B), edist u v)
        ⟨invMap a, ⟨a, ha, rfl⟩, rfl⟩)
      (biInf_le (fun v ↦ edist a.1⁻¹ v) ⟨invMap b, ⟨b, hb, rfl⟩, rfl⟩)
  have hed_lt : edist a.1⁻¹ b.1⁻¹ < ((N : ℝ≥0∞))⁻¹ := by
    rw [edist_dist, Real.dist_eq, ← hδ_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr hinv_diff
  exact not_lt_of_ge (le_trans hinf_le (le_of_lt hed_lt)) hN

end ExampleTwo

/-! ### Proximal modules (Subsection 3.1, Definition 7, Lemma 3, Proposition 6) -/

section ProximalModule

/-- A left `R`-module `E` equipped with a Čech proximity `ζE` over a proximal ring `(R, ζR)` is a
**proximal `R`-module** if addition `E × E → E`, scalar multiplication `R × E → E`, and negation
`E → E` are proximally continuous. -/
def IsProximalModule {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (ζR : CechProximity R) (ζE : CechProximity E) : Prop :=
  (ζE.prod ζE).IsProximalContinuous ζE (fun p : E × E ↦ p.1 + p.2) ∧
    (ζR.prod ζE).IsProximalContinuous ζE (fun p : R × E ↦ p.1 • p.2) ∧
    ζE.IsProximalContinuous ζE Neg.neg

/-- Definitional unfolding of `IsProximalModule`. -/
lemma isProximalModule_def {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (ζR : CechProximity R) (ζE : CechProximity E) :
    IsProximalModule ζR ζE =
      ((ζE.prod ζE).IsProximalContinuous ζE (fun p : E × E ↦ p.1 + p.2) ∧
        (ζR.prod ζE).IsProximalContinuous ζE (fun p : R × E ↦ p.1 • p.2) ∧
        ζE.IsProximalContinuous ζE Neg.neg) := by rfl

/-- Characterization of `IsProximalModule`. -/
@[simp, grind =]
lemma isProximalModule_iff {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    {ζR : CechProximity R} {ζE : CechProximity E} :
    IsProximalModule ζR ζE ↔
      (ζE.prod ζE).IsProximalContinuous ζE (fun p : E × E ↦ p.1 + p.2) ∧
        (ζR.prod ζE).IsProximalContinuous ζE (fun p : R × E ↦ p.1 • p.2) ∧
        ζE.IsProximalContinuous ζE Neg.neg := by rfl

/-- Every proximal module is a proximal additive group. -/
lemma IsProximalModule.toIsProximalAddGroup {R E : Type*} [Ring R] [AddCommGroup E]
    [Module R E] {ζR : CechProximity R} {ζE : CechProximity E} (hM : IsProximalModule ζR ζE) :
    IsProximalAddGroup ζE :=
  isProximalAddGroup_iff.mpr ⟨hM.1, hM.2.2⟩

/-- Addition in a proximal module is proximally continuous. -/
lemma IsProximalModule.isProximalContinuous_add {R E : Type*} [Ring R] [AddCommGroup E]
    [Module R E] {ζR : CechProximity R} {ζE : CechProximity E} (hM : IsProximalModule ζR ζE) :
    (ζE.prod ζE).IsProximalContinuous ζE (fun p : E × E ↦ p.1 + p.2) := hM.1

/-- Scalar multiplication in a proximal module is proximally continuous. -/
lemma IsProximalModule.isProximalContinuous_smul {R E : Type*} [Ring R] [AddCommGroup E]
    [Module R E] {ζR : CechProximity R} {ζE : CechProximity E} (hM : IsProximalModule ζR ζE) :
    (ζR.prod ζE).IsProximalContinuous ζE (fun p : R × E ↦ p.1 • p.2) := hM.2.1

/-- Negation in a proximal module is proximally continuous. -/
lemma IsProximalModule.isProximalContinuous_neg {R E : Type*} [Ring R] [AddCommGroup E]
    [Module R E] {ζR : CechProximity R} {ζE : CechProximity E} (hM : IsProximalModule ζR ζE) :
    ζE.IsProximalContinuous ζE Neg.neg := hM.2.2

/-- Every unital proximal ring is a proximal left module over itself. -/
theorem IsProximalRing.toIsProximalModule_self {R : Type*} [Ring R]
    {ζ : CechProximity R} (hR : IsProximalRing ζ) :
    IsProximalModule ζ ζ :=
  ⟨hR.isProximalContinuous_add, hR.isProximalContinuous_mul, hR.isProximalContinuous_neg⟩

/-- Every left `R`-module equipped with the indiscrete Čech proximity is a proximal `R`-module
over `(R, indiscrete R)`. -/
theorem isProximalModule_indiscrete (R E : Type*) [Ring R] [AddCommGroup E] [Module R E] :
    IsProximalModule (indiscrete R) (indiscrete E) := by
  refine ⟨fun A B hAB ↦ ?_, fun A B hAB ↦ ?_, fun A B hAB ↦ ?_⟩
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ((indiscrete E).prod (indiscrete E)).nonempty_of_rel hAB
    exact rel_indiscrete_iff.mpr ⟨⟨a.1 + a.2, a, ha, rfl⟩, ⟨b.1 + b.2, b, hb, rfl⟩⟩
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ((indiscrete R).prod (indiscrete E)).nonempty_of_rel hAB
    exact rel_indiscrete_iff.mpr ⟨⟨a.1 • a.2, a, ha, rfl⟩, ⟨b.1 • b.2, b, hb, rfl⟩⟩
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (indiscrete E).nonempty_of_rel hAB
    exact rel_indiscrete_iff.mpr ⟨⟨-a, a, ha, rfl⟩, ⟨-b, b, hb, rfl⟩⟩

private lemma rel_prod_discrete_of_finite {X Y : Type*} [Finite X] [Finite Y]
    {A B : Set (X × Y)} (hAB : ((discrete X).prod (discrete Y)).Rel A B) :
    (A ∩ B).Nonempty := by
  classical
  let s : Finset (Set (X × Y)) := A.toFinite.toFinset.image fun p ↦ ({p} : Set (X × Y))
  let t : Finset (Set (X × Y)) := B.toFinite.toFinset.image fun p ↦ ({p} : Set (X × Y))
  have hs : A ⊆ ⋃ u ∈ s, u := by
    intro p hp
    refine mem_iUnion₂.mpr ⟨{p}, ?_, mem_singleton p⟩
    exact Finset.mem_image.mpr ⟨p, (Set.Finite.mem_toFinset _).mpr hp, rfl⟩
  have ht : B ⊆ ⋃ v ∈ t, v := by
    intro p hp
    refine mem_iUnion₂.mpr ⟨{p}, ?_, mem_singleton p⟩
    exact Finset.mem_image.mpr ⟨p, (Set.Finite.mem_toFinset _).mpr hp, rfl⟩
  obtain ⟨u, hu, v, hv, h1, h2⟩ := rel_prod_iff.mp hAB s t hs ht
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨x₁, hx₁p, hx₁q⟩ := rel_discrete_iff.mp h1
  obtain ⟨y₁, hy₁p, hy₁q⟩ := rel_discrete_iff.mp h2
  simp only [image_singleton, mem_singleton_iff] at hx₁p hx₁q hy₁p hy₁q
  have hpq : p = q := Prod.ext (hx₁p.symm.trans hx₁q) (hy₁p.symm.trans hy₁q)
  subst hpq
  exact ⟨p, (Set.Finite.mem_toFinset _).mp hp, (Set.Finite.mem_toFinset _).mp hq⟩

/-- Every finite left `R`-module over a finite ring `R`, both equipped with the discrete Čech
proximity, is a proximal `R`-module. -/
theorem isProximalModule_discrete_of_finite (R E : Type*) [Ring R] [AddCommGroup E] [Module R E]
    [Finite R] [Finite E] :
    IsProximalModule (discrete R) (discrete E) := by
  refine ⟨fun A B hAB ↦ ?_, fun A B hAB ↦ ?_, fun A B hAB ↦ ?_⟩
  · obtain ⟨p, hpA, hpB⟩ := rel_prod_discrete_of_finite hAB
    exact rel_discrete_iff.mpr ⟨p.1 + p.2, ⟨p, hpA, rfl⟩, ⟨p, hpB, rfl⟩⟩
  · obtain ⟨p, hpA, hpB⟩ := rel_prod_discrete_of_finite hAB
    exact rel_discrete_iff.mpr ⟨p.1 • p.2, ⟨p, hpA, rfl⟩, ⟨p, hpB, rfl⟩⟩
  · obtain ⟨x, hxA, hxB⟩ := rel_discrete_iff.mp hAB
    exact rel_discrete_iff.mpr ⟨-x, ⟨x, hxA, rfl⟩, ⟨x, hxB, rfl⟩⟩

/-- For any `ε ∈ E` in a proximal `R`-module, the orbit map `w ↦ w • ε` from `R` to `E` is
proximally continuous. -/
theorem IsProximalModule.isProximalContinuous_smulRight {R E : Type*} [Ring R]
    [AddCommGroup E] [Module R E] {ζR : CechProximity R} {ζE : CechProximity E}
    (hM : IsProximalModule ζR ζE) (ε : E) :
    ζR.IsProximalContinuous ζE (fun w : R ↦ w • ε) :=
  hM.isProximalContinuous_smul.comp
    ((isProximalContinuous_id ζR).prodMk (isProximalContinuous_const ζR ζE ε))

/-- For any `r ∈ R` in a proximal `R`-module, left scalar multiplication `e ↦ r • e` is proximally
continuous. -/
theorem IsProximalModule.isProximalContinuous_smulLeft {R E : Type*} [Ring R]
    [AddCommGroup E] [Module R E] {ζR : CechProximity R} {ζE : CechProximity E}
    (hM : IsProximalModule ζR ζE) (r : R) :
    ζE.IsProximalContinuous ζE (fun e : E ↦ r • e) :=
  hM.isProximalContinuous_smul.comp
    ((isProximalContinuous_const ζE ζR r).prodMk (isProximalContinuous_id ζE))

/-- If `r ∈ R` is invertible, then left scalar multiplication `e ↦ r • e` on a proximal `R`-module
is a proximal homeomorphism. -/
theorem IsProximalModule.isProximalHomeomorph_smulLeft {R E : Type*} [Ring R]
    [AddCommGroup E] [Module R E] {ζR : CechProximity R} {ζE : CechProximity E}
    (hM : IsProximalModule ζR ζE) {r : R} (hr : IsUnit r) :
    ζE.IsProximalHomeomorph ζE (fun e : E ↦ r • e) := by
  obtain ⟨u, rfl⟩ := hr
  exact ⟨hM.isProximalContinuous_smulLeft (u : R), fun e ↦ (↑u⁻¹ : R) • e,
    fun e ↦ inv_smul_smul u e, fun e ↦ smul_inv_smul u e,
    hM.isProximalContinuous_smulLeft (↑u⁻¹ : R)⟩

/-- The direct product `∀ j, A j` of any indexed family (in particular, any finite family) of
proximal `R`-modules over `(R, ζR)`, equipped with the Leader product proximity
`CechProximity.pi ζA`, is a proximal `R`-module. -/
theorem IsProximalModule.pi {R : Type*} [Ring R] {ζR : CechProximity R}
    {J : Type*} {A : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, Module R (A j)]
    {ζA : ∀ j, CechProximity (A j)} (h : ∀ j, IsProximalModule ζR (ζA j)) :
    IsProximalModule ζR (CechProximity.pi ζA) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isProximalContinuous_pi_iff]
    intro j
    exact (h j).isProximalContinuous_add.comp
      (((isProximalContinuous_eval ζA j).comp (isProximalContinuous_fst _ _)).prodMk
        ((isProximalContinuous_eval ζA j).comp (isProximalContinuous_snd _ _)))
  · rw [isProximalContinuous_pi_iff]
    intro j
    exact (h j).isProximalContinuous_smul.comp
      ((isProximalContinuous_fst ζR (CechProximity.pi ζA)).prodMk
        ((isProximalContinuous_eval ζA j).comp
          (isProximalContinuous_snd ζR (CechProximity.pi ζA))))
  · rw [isProximalContinuous_pi_iff]
    intro j
    exact (h j).isProximalContinuous_neg.comp (isProximalContinuous_eval ζA j)

end ProximalModule

end Papers.arxiv_2509_01466
