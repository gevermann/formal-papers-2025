module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hulse, "Unique Bernoulli Gibbs states
   and g -measures", arXiv:2504.15750, https://arxiv.org/abs/2504.15750, DOI:
   https://doi.org/10.1017/etds.2026.10330. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15750.Specification

import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Interaction Potentials and Specification Sequences

Interaction potentials, uniform norms, potential variations, finite-volume Hamiltonians, Gibbs
specifications induced by summable potentials, and specification sequences on product spaces.

## Main declarations (`Papers.arxiv_2504_15750.*`)

- `InteractionPotential`, `InteractionPotential.IsShiftInvariant`,
  `InteractionPotential.IsReflectionInvariant`: measurable local interaction potentials and
  lattice symmetries.
- `InteractionPotential.potNorm`, `InteractionPotential.potVar`: uniform norm
  $\|\Phi_\Lambda\|_\infty$ and oscillation $\mathrm{var}(\Phi_\Lambda)$.
- `InteractionPotential.IsSummablePotential`, `InteractionPotential.hamiltonian`,
  `Specification.ofPotential`: summable potentials, finite-volume Hamiltonians, and associated
  DLR specifications $\mathcal{V}_\Phi$.
- `SpecSeq`, `SpecSeq.ofNatInterval`, `SpecSeq.IsFor`, `SpecSeq.weight`: specification sequences
  $\{\Lambda_n, f_n\}_{n=0}^\infty$ and their normalized finite-volume weights.

## Source correspondence

In `main.tex` (Sections 1–2 & 5):
- Lines 183–203 (`\eqref{eq:pot}`): `InteractionPotential`, `InteractionPotential.potNorm`,
  `InteractionPotential.IsSummablePotential`, `InteractionPotential.hamiltonian`,
  `Specification.ofPotential`.
- Lines 364–366, 627–630 & 1244–1271: `InteractionPotential.potVar`,
  `InteractionPotential.potVar_le_two_mul_potNorm`, `InteractionPotential.potVar_map_addLeft`,
  `InteractionPotential.IsReflectionInvariant`.
- Lines 566–606 (`\eqref{eq:fdef}`): `SpecSeq`, `SpecSeq.ofNatInterval`, `SpecSeq.IsFor`,
  `SpecSeq.weight`, `SpecSeq.weight_consistent`.
-/

public section

namespace Papers.arxiv_2504_15750

open MeasureTheory hiding cylinder
open ProbabilityTheory SymbolicDynamics.FullShift Set Filter Topology

/-! ### Interaction potentials, potential variation, and Gibbs specifications -/

section InteractionPotentials

/-- An interaction potential $\Phi = \{\Phi_\Lambda\}_{\Lambda \in \mathcal{C}}$ with
$\Phi_\Lambda$ measurable wrt $\mathcal{B}_\Lambda$. -/
structure InteractionPotential (I S : Type*) [MeasurableSpace S] where
  /-- Interaction energy $\Phi_\Lambda(x)$ on finite volume $\Lambda$. -/
  val : Finset I → (I → S) → ℝ
  /-- $\mathcal{B}_\Lambda$-measurability of $\Phi_\Lambda$. -/
  measurable : ∀ Λ : Finset I, Measurable[cylinderEvents (Λ : Set I)] (val Λ)

namespace InteractionPotential
section Basic
variable {I S : Type*} [MeasurableSpace S] (Φ : InteractionPotential I S)

/-- Extensionality of interaction potentials by pointwise equality of local energies. -/
@[ext] theorem ext {Φ₁ Φ₂ : InteractionPotential I S}
    (h : ∀ Λ x, Φ₁.val Λ x = Φ₂.val Λ x) : Φ₁ = Φ₂ := by
  cases Φ₁; cases Φ₂; congr; ext Λ x; exact h Λ x
/-- Equality of interaction potentials from equality of local energy functions on every volume. -/
theorem eq_of_val_eq {Φ₁ Φ₂ : InteractionPotential I S} (h : ∀ Λ, Φ₁.val Λ = Φ₂.val Λ) :
    Φ₁ = Φ₂ := ext fun Λ x ↦ congrFun (h Λ) x

/-- Shift invariance of an interaction potential on $S^{\mathbb{Z}}$. -/
def IsShiftInvariant (Φ : InteractionPotential ℤ S) : Prop := ∀ (i : ℤ) (Λ : Finset ℤ)
  (x : ℤ → S), Λ.Nonempty → Φ.val (Λ.map (Equiv.addLeft i).toEmbedding) x = Φ.val Λ (shift i x)
/-- Definitional unfolding of `InteractionPotential.IsShiftInvariant`. -/
theorem isShiftInvariant_def (Φ : InteractionPotential ℤ S) :
    Φ.IsShiftInvariant = ∀ (i : ℤ) (Λ : Finset ℤ) (x : ℤ → S), Λ.Nonempty →
      Φ.val (Λ.map (Equiv.addLeft i).toEmbedding) x = Φ.val Λ (shift i x) := by rfl
/-- Characterization of `InteractionPotential.IsShiftInvariant`. -/
@[simp, grind =] theorem isShiftInvariant_iff (Φ : InteractionPotential ℤ S) :
    Φ.IsShiftInvariant ↔ ∀ (i : ℤ) (Λ : Finset ℤ) (x : ℤ → S), Λ.Nonempty →
      Φ.val (Λ.map (Equiv.addLeft i).toEmbedding) x = Φ.val Λ (shift i x) := Iff.rfl

/-- Reflection invariance of an interaction potential on $S^{\mathbb{Z}}$ under $k \mapsto -k$. -/
def IsReflectionInvariant (Φ : InteractionPotential ℤ S) : Prop :=
  ∀ (Λ : Finset ℤ) (x : ℤ → S), Λ.Nonempty →
    Φ.val (Λ.map (Equiv.neg ℤ).toEmbedding) x = Φ.val Λ (fun k ↦ x (-k))
/-- Definitional unfolding of `InteractionPotential.IsReflectionInvariant`. -/
theorem isReflectionInvariant_def (Φ : InteractionPotential ℤ S) :
    Φ.IsReflectionInvariant = ∀ (Λ : Finset ℤ) (x : ℤ → S), Λ.Nonempty →
      Φ.val (Λ.map (Equiv.neg ℤ).toEmbedding) x = Φ.val Λ (fun k ↦ x (-k)) := by rfl
/-- Characterization of `InteractionPotential.IsReflectionInvariant`. -/
@[simp, grind =] theorem isReflectionInvariant_iff (Φ : InteractionPotential ℤ S) :
    Φ.IsReflectionInvariant ↔ ∀ (Λ : Finset ℤ) (x : ℤ → S), Λ.Nonempty →
      Φ.val (Λ.map (Equiv.neg ℤ).toEmbedding) x = Φ.val Λ (fun k ↦ x (-k)) := Iff.rfl

/-- Values of $\Phi_\Lambda$ depend only on coordinates in $\Lambda$. -/
theorem val_eq_of_agreeOn (Λ : Finset I) {x y : I → S} (hxy : agreeOn (Λ : Set I) x y) :
    Φ.val Λ x = Φ.val Λ y :=
  eq_of_measurable_cylinderEvents_of_agreeOn (Φ.measurable Λ) hxy
/-- Product measurability of $\Phi_\Lambda$. -/
theorem measurable_val (Λ : Finset I) : Measurable (Φ.val Λ) :=
  (Φ.measurable Λ).mono cylinderEvents_le_pi le_rfl
/-- Automatic continuity of $\Phi_\Lambda$ when $S$ carries the discrete topology. -/
theorem continuous_val [TopologicalSpace S] [DiscreteTopology S] (Λ : Finset I) :
    Continuous (Φ.val Λ) := continuous_iff_continuousAt.mpr fun x ↦
  ContinuousAt.congr (f := fun _ ↦ Φ.val Λ x) continuousAt_const
    (Filter.eventually_of_mem ((isOpen_cylinder Λ x).mem_nhds fun _ _ ↦ rfl)
      fun _ hy ↦ (Φ.val_eq_of_agreeOn Λ (agreeOn_iff.mpr hy)).symm)

/-- Uniform norm $\|\Phi_\Lambda\|_\infty = \sup_x |\Phi_\Lambda(x)|$. -/
noncomputable def potNorm (Λ : Finset I) : ℝ :=
  sSup (Set.range fun x : I → S ↦ |Φ.val Λ x|)
/-- Definitional unfolding of `potNorm`. -/
theorem potNorm_def (Λ : Finset I) :
    Φ.potNorm Λ = sSup (Set.range fun x : I → S ↦ |Φ.val Λ x|) := by rfl
/-- Nonnegativity of `potNorm`. -/
theorem potNorm_nonneg (Λ : Finset I) : 0 ≤ Φ.potNorm Λ :=
  Real.sSup_nonneg fun _ ⟨_, hr⟩ ↦ hr ▸ abs_nonneg _
/-- Uniform bound $|\Phi_\Lambda(x)| \le \|\Phi_\Lambda\|_\infty$. -/
theorem abs_val_le_potNorm [Finite S] (Λ : Finset I) (x : I → S) :
    |Φ.val Λ x| ≤ Φ.potNorm Λ := by
  classical
  have hsub : (Set.range fun y : I → S ↦ |Φ.val Λ y|) ⊆
      Set.range (fun ζ : Λ → S ↦ |Φ.val Λ (patch Λ x ζ)|) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨Λ.restrict y, congrArg abs (Φ.val_eq_of_agreeOn Λ (agreeOn_iff.mpr fun i hi ↦ ?_)).symm⟩
    rw [patch_of_mem (Finset.mem_coe.mp hi)]; rfl
  exact le_csSup ((Set.finite_range _).bddAbove.mono hsub) ⟨x, rfl⟩
/-- Least upper bound property for `potNorm`. -/
theorem potNorm_le_of_forall {Λ : Finset I} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : I → S, |Φ.val Λ x| ≤ c) : Φ.potNorm Λ ≤ c :=
  Real.sSup_le (fun _ ⟨x, hx⟩ ↦ hx ▸ h x) hc
/-- Shift invariance of `potNorm` on nonempty finite volumes in $\mathbb{Z}$. -/
theorem potNorm_map_addLeft {Φ : InteractionPotential ℤ S}
    (hshift : Φ.IsShiftInvariant) (i : ℤ) {Λ : Finset ℤ} (hΛ : Λ.Nonempty) :
    Φ.potNorm (Λ.map (Equiv.addLeft i).toEmbedding) = Φ.potNorm Λ := by
  rw [potNorm_def, potNorm_def]; congr 1; ext r; simp only [Set.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨shift i x, by rwa [hshift i Λ x hΛ] at hx⟩,
    fun ⟨y, hy⟩ ↦ ⟨shift (-i) y, ?_⟩⟩
  rw [hshift i Λ (shift (-i) y) hΛ, show shift i (shift (-i) y) = y by ext k; simp [shift_apply]]
  exact hy
/-- Reflection invariance of `potNorm` on nonempty finite volumes in $\mathbb{Z}$. -/
theorem potNorm_map_neg {Φ : InteractionPotential ℤ S}
    (hrefl : Φ.IsReflectionInvariant) {Λ : Finset ℤ} (hΛ : Λ.Nonempty) :
    Φ.potNorm (Λ.map (Equiv.neg ℤ).toEmbedding) = Φ.potNorm Λ := by
  rw [potNorm_def, potNorm_def]; congr 1; ext r; simp only [Set.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨fun k ↦ x (-k), by rwa [hrefl Λ x hΛ] at hx⟩,
    fun ⟨y, hy⟩ ↦ ⟨fun k ↦ y (-k), ?_⟩⟩
  rw [hrefl Λ (fun k ↦ y (-k)) hΛ, show (fun k ↦ y (- -k)) = y by ext k; simp]; exact hy

/-- Variation $\mathrm{var}(\Phi_\Lambda) = \sup_{x, y} |\Phi_\Lambda(x) - \Phi_\Lambda(y)|$. -/
noncomputable def potVar (Λ : Finset I) : ℝ :=
  sSup (Set.range fun p : (I → S) × (I → S) ↦ |Φ.val Λ p.1 - Φ.val Λ p.2|)
/-- Definitional unfolding of `potVar`. -/
theorem potVar_def (Λ : Finset I) : Φ.potVar Λ =
    sSup (Set.range fun p : (I → S) × (I → S) ↦ |Φ.val Λ p.1 - Φ.val Λ p.2|) := by rfl
/-- Nonnegativity of `potVar`. -/
theorem potVar_nonneg (Λ : Finset I) : 0 ≤ Φ.potVar Λ :=
  Real.sSup_nonneg fun _ ⟨_, hr⟩ ↦ hr ▸ abs_nonneg _
/-- Pairwise oscillation bound
$|\Phi_\Lambda(x) - \Phi_\Lambda(y)| \le \mathrm{var}(\Phi_\Lambda)$. -/
theorem abs_sub_val_le_potVar [Finite S] (Λ : Finset I) (x y : I → S) :
    |Φ.val Λ x - Φ.val Λ y| ≤ Φ.potVar Λ := by
  classical
  have hsub : (Set.range fun p : (I → S) × (I → S) ↦ |Φ.val Λ p.1 - Φ.val Λ p.2|) ⊆
      Set.range (fun q : (Λ → S) × (Λ → S) ↦
        |Φ.val Λ (patch Λ x q.1) - Φ.val Λ (patch Λ x q.2)|) := by
    rintro _ ⟨⟨u, v⟩, rfl⟩
    refine ⟨(Λ.restrict u, Λ.restrict v), congrArg abs (congrArg₂ Sub.sub ?_ ?_).symm⟩ <;>
      exact Φ.val_eq_of_agreeOn Λ (agreeOn_iff.mpr fun i hi ↦ by
        rw [patch_of_mem (Finset.mem_coe.mp hi)]; rfl)
  exact le_csSup ((Set.finite_range _).bddAbove.mono hsub) ⟨(x, y), rfl⟩
/-- Signed difference bound $\Phi_\Lambda(x) - \Phi_\Lambda(y) \le \mathrm{var}(\Phi_\Lambda)$. -/
theorem sub_val_le_potVar [Finite S] (Λ : Finset I) (x y : I → S) :
    Φ.val Λ x - Φ.val Λ y ≤ Φ.potVar Λ :=
  (le_abs_self _).trans (Φ.abs_sub_val_le_potVar Λ x y)
/-- Least upper bound property for `potVar`. -/
theorem potVar_le_of_forall {Λ : Finset I} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y : I → S, |Φ.val Λ x - Φ.val Λ y| ≤ c) : Φ.potVar Λ ≤ c :=
  Real.sSup_le (fun _ ⟨p, hp⟩ ↦ hp ▸ h p.1 p.2) hc
/-- Comparison $\mathrm{var}(\Phi_\Lambda) \le 2 \|\Phi_\Lambda\|_\infty$. -/
theorem potVar_le_two_mul_potNorm [Finite S] (Λ : Finset I) :
    Φ.potVar Λ ≤ 2 * Φ.potNorm Λ :=
  Φ.potVar_le_of_forall (by linarith [Φ.potNorm_nonneg Λ]) fun x y ↦ by
    have hx := Φ.abs_val_le_potNorm Λ x
    have hy := Φ.abs_val_le_potNorm Λ y
    calc |Φ.val Λ x - Φ.val Λ y| = |Φ.val Λ x + -Φ.val Λ y| := rfl
      _ ≤ |Φ.val Λ x| + |-Φ.val Λ y| := abs_add_le _ _
      _ = |Φ.val Λ x| + |Φ.val Λ y| := by rw [abs_neg]
      _ ≤ 2 * Φ.potNorm Λ := by linarith
/-- Shift invariance of `potVar` on nonempty finite volumes in $\mathbb{Z}$. -/
theorem potVar_map_addLeft {Φ : InteractionPotential ℤ S}
    (hshift : Φ.IsShiftInvariant) (i : ℤ) {Λ : Finset ℤ} (hΛ : Λ.Nonempty) :
    Φ.potVar (Λ.map (Equiv.addLeft i).toEmbedding) = Φ.potVar Λ := by
  rw [potVar_def, potVar_def]; congr 1; ext r; simp only [Set.mem_range, Prod.exists]
  refine ⟨fun ⟨x, y, hxy⟩ ↦ ⟨shift i x, shift i y, by
      rwa [hshift i Λ x hΛ, hshift i Λ y hΛ] at hxy⟩,
    fun ⟨u, v, huv⟩ ↦ ⟨shift (-i) u, shift (-i) v, ?_⟩⟩
  have hsh : ∀ z : ℤ → S, shift i (shift (-i) z) = z := fun z ↦ by ext k; simp [shift_apply]
  rw [hshift i Λ _ hΛ, hshift i Λ _ hΛ, hsh u, hsh v]; exact huv
/-- Reflection invariance of `potVar` on nonempty finite volumes in $\mathbb{Z}$. -/
theorem potVar_map_neg {Φ : InteractionPotential ℤ S}
    (hrefl : Φ.IsReflectionInvariant) {Λ : Finset ℤ} (hΛ : Λ.Nonempty) :
    Φ.potVar (Λ.map (Equiv.neg ℤ).toEmbedding) = Φ.potVar Λ := by
  rw [potVar_def, potVar_def]; congr 1; ext r; simp only [Set.mem_range, Prod.exists]
  refine ⟨fun ⟨x, y, hxy⟩ ↦ ⟨fun k ↦ x (-k), fun k ↦ y (-k), by
      rwa [hrefl Λ x hΛ, hrefl Λ y hΛ] at hxy⟩,
    fun ⟨u, v, huv⟩ ↦ ⟨fun k ↦ u (-k), fun k ↦ v (-k), ?_⟩⟩
  have hneg : ∀ z : ℤ → S, (fun k ↦ z (- -k)) = z := fun z ↦ by ext k; simp
  rw [hrefl Λ _ hΛ, hrefl Λ _ hΛ, hneg u, hneg v]; exact huv

/-- Uniform summability $\sum_{\Lambda \ni i} \|\Phi_\Lambda\|_\infty < \infty$ for all $i$. -/
def IsSummablePotential : Prop :=
  ∀ i : I, Summable fun Λ : {Λ : Finset I // i ∈ Λ} ↦ Φ.potNorm Λ.1
/-- Definitional unfolding of `IsSummablePotential`. -/
theorem isSummablePotential_def :
    Φ.IsSummablePotential = ∀ i : I, Summable fun Λ : {Λ : Finset I // i ∈ Λ} ↦ Φ.potNorm Λ.1 := by
  rfl
/-- Characterization of `IsSummablePotential`. -/
@[simp, grind =] theorem isSummablePotential_iff :
    Φ.IsSummablePotential ↔ ∀ i : I, Summable fun Λ : {Λ : Finset I // i ∈ Λ} ↦ Φ.potNorm Λ.1 :=
  Iff.rfl

/-- Summability of $\mathrm{var}(\Phi_\Lambda)$ over $\Lambda \ni i$ for summable potentials. -/
theorem summable_potVar_mem [Finite S] (hsum : Φ.IsSummablePotential) (i : I) :
    Summable fun Λ : {Λ : Finset I // i ∈ Λ} ↦ Φ.potVar Λ.1 :=
  Summable.of_nonneg_of_le (fun Λ ↦ Φ.potVar_nonneg Λ.1)
    (fun Λ ↦ Φ.potVar_le_two_mul_potNorm Λ.1) ((hsum i).mul_left 2)
/-- Summability of $\Phi_\Lambda(x)$ over $\Lambda \ni i$ for summable potentials. -/
theorem summable_val_mem [Finite S] (hsum : Φ.IsSummablePotential) (i : I) (x : I → S) :
    Summable fun Λ : {Λ : Finset I // i ∈ Λ} ↦ Φ.val Λ.1 x :=
  (hsum i).of_norm_bounded fun Λ ↦ by simpa [Real.norm_eq_abs] using Φ.abs_val_le_potNorm Λ.1 x
/-- Summability of $\|\Phi_K\|_\infty$ over nonempty $K$ intersecting $\Lambda$. -/
theorem summable_potNorm_not_disjoint (hsum : Φ.IsSummablePotential) (Λ : Finset I) :
    Summable fun K : {K : Finset I // K.Nonempty ∧ ¬ Disjoint K Λ} ↦ Φ.potNorm K.1 := by
  classical
  have hsite : ∀ i : I, Summable fun K : Finset I ↦ if i ∈ K then Φ.potNorm K else 0 := fun i ↦ by
    let s : Set (Finset I) := {K | i ∈ K}
    have h1 : Summable (Φ.potNorm ∘ ((↑) : s → Finset I)) :=
      (Equiv.summable_iff (⟨fun K ↦ ⟨K.1, K.2⟩, fun K ↦ ⟨K.1, K.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩ : s ≃ {Λ : Finset I // i ∈ Λ})).mpr (hsum i)
    convert (summable_subtype_iff_indicator (s := s)).mp h1 using 1
    ext K; by_cases hK : i ∈ K <;> simp [s, hK]
  refine Summable.of_nonneg_of_le (fun _ ↦ Φ.potNorm_nonneg _) (fun K ↦ ?_)
    ((summable_sum (s := Λ) fun i _ ↦ hsite i).subtype (fun K ↦ K.Nonempty ∧ ¬ Disjoint K Λ))
  obtain ⟨i, hiK, hiΛ⟩ := Finset.not_disjoint_iff.mp K.2.2
  simpa [hiK] using Finset.single_le_sum (f := fun i ↦ if i ∈ K.1 then Φ.potNorm K.1 else 0)
    (fun j _ ↦ by by_cases hj : j ∈ K.1 <;> simp [hj, Φ.potNorm_nonneg]) hiΛ
/-- Summability of $\mathrm{var}(\Phi_K)$ over nonempty $K$ intersecting $\Lambda$. -/
theorem summable_potVar_not_disjoint [Finite S] (hsum : Φ.IsSummablePotential) (Λ : Finset I) :
    Summable fun K : {K : Finset I // K.Nonempty ∧ ¬ Disjoint K Λ} ↦ Φ.potVar K.1 :=
  Summable.of_nonneg_of_le (fun K ↦ Φ.potVar_nonneg K.1)
    (fun K ↦ Φ.potVar_le_two_mul_potNorm K.1) ((Φ.summable_potNorm_not_disjoint hsum Λ).mul_left 2)
/-- Summability of $\Phi_K(x)$ over nonempty $K$ intersecting $\Lambda$. -/
theorem summable_val_not_disjoint [Finite S] (hsum : Φ.IsSummablePotential) (Λ : Finset I)
    (x : I → S) : Summable fun K : {K : Finset I // K.Nonempty ∧ ¬ Disjoint K Λ} ↦ Φ.val K.1 x :=
  (Φ.summable_potNorm_not_disjoint hsum Λ).of_norm_bounded fun K ↦ by
    simpa [Real.norm_eq_abs] using Φ.abs_val_le_potNorm K.1 x

/-- Hamiltonian $H_\Lambda^\Phi(x) = \sum_{K \in \mathcal{C},\, K \cap \Lambda \neq \emptyset}
\Phi_K(x)$. -/
noncomputable def hamiltonian (Λ : Finset I) (x : I → S) : ℝ :=
  ∑' K : {K : Finset I // K.Nonempty ∧ ¬ Disjoint K Λ}, Φ.val K.1 x
/-- Definitional unfolding of `hamiltonian`. -/
theorem hamiltonian_def (Λ : Finset I) (x : I → S) :
    Φ.hamiltonian Λ x =
      ∑' K : {K : Finset I // K.Nonempty ∧ ¬ Disjoint K Λ}, Φ.val K.1 x := by rfl
/-- Measurability of the Hamiltonian `Φ.hamiltonian Λ`. -/
theorem measurable_hamiltonian [Finite S] (hsum : Φ.IsSummablePotential) (Λ : Finset I) :
    Measurable (Φ.hamiltonian Λ) := by
  let supp : Set {K : Finset I // K.Nonempty ∧ ¬ Disjoint K Λ} :=
    Function.support fun K ↦ Φ.potNorm K.1
  have hcnt : Countable supp :=
    (Φ.summable_potNorm_not_disjoint hsum Λ).countable_support.to_subtype
  have heq : Φ.hamiltonian Λ = fun x ↦ ∑' K : supp, Φ.val K.1.1 x := funext fun x ↦ by
    rw [hamiltonian_def]
    refine (tsum_subtype_eq_of_support_subset (s := supp) fun K hK ↦ ?_).symm
    contrapose hK; have hle := Φ.abs_val_le_potNorm K.1 x
    rw [show Φ.potNorm K.1 = 0 by simpa [supp] using hK, abs_nonpos_iff] at hle; simp [hle]
  rw [heq]; exact Measurable.tsum fun K ↦ Φ.measurable_val K.1.1
/-- Continuity of the Hamiltonian `Φ.hamiltonian Λ` when $S$ has the discrete topology. -/
theorem continuous_hamiltonian [Finite S] [TopologicalSpace S] [DiscreteTopology S]
    (hsum : Φ.IsSummablePotential) (Λ : Finset I) : Continuous (Φ.hamiltonian Λ) := by
  rw [show Φ.hamiltonian Λ = fun x ↦
    ∑' K : {K : Finset I // K.Nonempty ∧ ¬ Disjoint K Λ}, Φ.val K.1 x from rfl]
  exact continuous_tsum (fun K ↦ Φ.continuous_val K.1) (Φ.summable_potNorm_not_disjoint hsum Λ)
    fun K x ↦ by simpa [Real.norm_eq_abs] using Φ.abs_val_le_potNorm K.1 x

end Basic
end InteractionPotential

namespace Specification
section OfPotential
variable {I S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]

/-- Gibbs specification $\mathcal{V}_\Phi$ induced by a summable interaction potential $\Phi$. -/
noncomputable def ofPotential (Φ : InteractionPotential I S) (hsum : Φ.IsSummablePotential) :
    Specification I S where
  phi Λ x := Real.exp (-Φ.hamiltonian Λ x) /
    sumOutside Λ x (fun y ↦ Real.exp (-Φ.hamiltonian Λ y))
  nonneg Λ x := div_nonneg (Real.exp_pos _).le (sumOutside_nonneg Λ x fun _ ↦ (Real.exp_pos _).le)
  measurable Λ :=
    (Φ.measurable_hamiltonian hsum Λ).neg.exp.div
      (measurable_sumOutside Λ (Φ.measurable_hamiltonian hsum Λ).neg.exp)
  sum_eq_one Λ x _ := by
    classical
    let E (y : I → S) := Real.exp (-Φ.hamiltonian Λ y)
    have hZ : sumOutside Λ x E ≠ 0 := (sumOutside_pos Λ x fun _ ↦ Real.exp_pos _).ne'
    have hden : ∀ ζ : Λ → S, sumOutside Λ (patch Λ x ζ) E = sumOutside Λ x E := fun ζ ↦
      sumOutside_eq_of_agreeOn_compl (agreeOn_patch_compl Λ x ζ) _
    have hsub : ∀ ζ : Λ → S, E (patch Λ x ζ) / sumOutside Λ (patch Λ x ζ) E =
        E (patch Λ x ζ) * (sumOutside Λ x E)⁻¹ := fun ζ ↦ by rw [div_eq_mul_inv, hden ζ]
    rw [show sumOutside Λ x (fun y ↦ E y / sumOutside Λ y E) = sumOutside Λ x E / sumOutside Λ x E
      from by rw [sumOutside_def, Finset.sum_congr rfl fun ζ _ ↦ hsub ζ, ← Finset.sum_mul,
        ← sumOutside_def (g := E), div_eq_mul_inv], div_self hZ]
  consistent {K Λ} _ hKΛ x := by
    classical
    let AΛ := {M : Finset I // M.Nonempty ∧ ¬ Disjoint M Λ}
    let D := {M : Finset I // M.Nonempty ∧ ¬ Disjoint M Λ ∧ Disjoint M K}
    have hsplit : ∀ y, Φ.hamiltonian Λ y = Φ.hamiltonian K y + ∑' M : D, Φ.val M.1 y := by
      intro y
      have hts := (Φ.summable_val_not_disjoint hsum Λ y).tsum_subtype_add_tsum_subtype_compl
        {M : AΛ | ¬ Disjoint M.1 K}
      let e1 : {M : AΛ // M ∈ {M : AΛ | ¬ Disjoint M.1 K}} ≃
          {M : Finset I // M.Nonempty ∧ ¬ Disjoint M K} :=
        ⟨fun M ↦ ⟨M.1.1, M.1.2.1, M.2⟩, fun M ↦ ⟨⟨M.1, M.2.1, Finset.not_disjoint_iff.mpr
          (let ⟨i, hiM, hiK⟩ := Finset.not_disjoint_iff.mp M.2.2; ⟨i, hiM, hKΛ hiK⟩)⟩, M.2.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      let e2 : {M : AΛ // M ∉ {M : AΛ | ¬ Disjoint M.1 K}} ≃ D :=
        ⟨fun M ↦ ⟨M.1.1, M.1.2.1, M.1.2.2, not_not.mp M.2⟩,
          fun M ↦ ⟨⟨M.1, M.2.1, M.2.2.1⟩, not_not.mpr M.2.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Φ.hamiltonian_def Λ y, Φ.hamiltonian_def K y, ← hts,
        ← e1.tsum_eq (fun M ↦ Φ.val M.1 y), ← e2.tsum_eq (fun M ↦ Φ.val M.1 y)]; rfl
    have hD_const : ∀ y, agreeOn ((K : Set I)ᶜ) y x →
        (∑' M : D, Φ.val M.1 y) = ∑' M : D, Φ.val M.1 x := fun y hy ↦ tsum_congr fun M ↦
      Φ.val_eq_of_agreeOn M.1 (agreeOn_iff.mpr fun i hi ↦
        agreeOn_iff.mp hy i (Finset.disjoint_left.mp M.2.2.2 hi))
    let c : ℝ := Real.exp (-∑' M : D, Φ.val M.1 x)
    have hZK : sumOutside K x (fun y ↦ Real.exp (-Φ.hamiltonian K y)) ≠ 0 :=
      (sumOutside_pos K x fun _ ↦ Real.exp_pos _).ne'
    have hden : ∀ ζ : K → S, sumOutside Λ (patch K x ζ) (fun z ↦ Real.exp (-Φ.hamiltonian Λ z)) =
        sumOutside Λ x (fun z ↦ Real.exp (-Φ.hamiltonian Λ z)) := fun ζ ↦
      sumOutside_eq_of_agreeOn_compl (agreeOn_mono (Set.compl_subset_compl.mpr hKΛ)
        (agreeOn_patch_compl K x ζ)) _
    have hsub : ∀ ζ : K → S, Real.exp (-Φ.hamiltonian Λ (patch K x ζ)) /
        sumOutside Λ (patch K x ζ) (fun z ↦ Real.exp (-Φ.hamiltonian Λ z)) =
        (Real.exp (-Φ.hamiltonian K (patch K x ζ)) * c) *
          (sumOutside Λ x (fun z ↦ Real.exp (-Φ.hamiltonian Λ z)))⁻¹ := fun ζ ↦ by
      rw [div_eq_mul_inv, hden ζ, hsplit (patch K x ζ), hD_const _ (agreeOn_patch_compl K x ζ),
        neg_add, Real.exp_add]
    have hsumK : sumOutside K x (fun y ↦ Real.exp (-Φ.hamiltonian Λ y) /
          sumOutside Λ y (fun z ↦ Real.exp (-Φ.hamiltonian Λ z))) =
        (sumOutside K x (fun y ↦ Real.exp (-Φ.hamiltonian K y)) * c) /
          sumOutside Λ x (fun y ↦ Real.exp (-Φ.hamiltonian Λ y)) := by
      rw [sumOutside_def, Finset.sum_congr rfl fun ζ _ ↦ hsub ζ, ← Finset.sum_mul,
        ← Finset.sum_mul, ← sumOutside_def (g := fun y ↦ Real.exp (-Φ.hamiltonian K y)),
        ← div_eq_mul_inv]
    rw [hsumK, show Real.exp (-Φ.hamiltonian Λ x) = Real.exp (-Φ.hamiltonian K x) * c by
      rw [hsplit x, neg_add, Real.exp_add]]; field_simp [hZK]

/-- Evaluation of `(Specification.ofPotential Φ hsum).phi`. -/
@[simp] theorem ofPotential_phi (Φ : InteractionPotential I S) (hsum : Φ.IsSummablePotential)
    (Λ : Finset I) (x : I → S) : (ofPotential Φ hsum).phi Λ x =
      Real.exp (-Φ.hamiltonian Λ x) /
        sumOutside Λ x (fun y ↦ Real.exp (-Φ.hamiltonian Λ y)) := by rfl
/-- `Specification.ofPotential Φ hsum` is positive. -/
theorem isPositive_ofPotential (Φ : InteractionPotential I S) (hsum : Φ.IsSummablePotential) :
    (ofPotential Φ hsum).IsPositive := (isPositive_iff _).mpr fun Λ x _ ↦
  div_pos (Real.exp_pos _) (sumOutside_pos Λ x fun _ ↦ Real.exp_pos _)
/-- `Specification.ofPotential Φ hsum` is continuous when $S$ has the discrete topology. -/
theorem isContinuous_ofPotential [TopologicalSpace S] [DiscreteTopology S]
    (Φ : InteractionPotential I S) (hsum : Φ.IsSummablePotential) :
    (ofPotential Φ hsum).IsContinuous := (isContinuous_iff _).mpr fun Λ _ ↦
  (Φ.continuous_hamiltonian hsum Λ).neg.rexp.div
    (continuous_sumOutside Λ (Φ.continuous_hamiltonian hsum Λ).neg.rexp)
    fun x ↦ (sumOutside_pos Λ x fun _ ↦ Real.exp_pos _).ne'
/-- `Specification.ofPotential Φ hsum` is shift-invariant when $\Phi$ is shift-invariant. -/
theorem isShiftInvariant_ofPotential (Φ : InteractionPotential ℤ S) (hsum : Φ.IsSummablePotential)
    (hshift : Φ.IsShiftInvariant) : (ofPotential Φ hsum).IsShiftInvariant := by
  rw [isShiftInvariant_iff]
  intro i Λ x _; let e : ℤ ≃ ℤ := Equiv.addLeft i; let Λ' := Λ.map e.toEmbedding
  have hham : ∀ z : ℤ → S, Φ.hamiltonian Λ' z = Φ.hamiltonian Λ (shift i z) := fun z ↦ by
    let eqv : {K : Finset ℤ // K.Nonempty ∧ ¬ Disjoint K Λ} ≃
        {M : Finset ℤ // M.Nonempty ∧ ¬ Disjoint M Λ'} :=
      ⟨fun K ↦ ⟨K.1.map e.toEmbedding, K.2.1.map, by rw [Finset.disjoint_map]; exact K.2.2⟩,
       fun M ↦ ⟨M.1.map e.symm.toEmbedding, M.2.1.map, fun h ↦
         M.2.2 (by simpa [Finset.map_map] using (Finset.disjoint_map e.toEmbedding).mpr h)⟩,
       fun _ ↦ Subtype.ext (by ext a; simp [e]), fun _ ↦ Subtype.ext (by ext a; simp [e])⟩
    rw [Φ.hamiltonian_def, Φ.hamiltonian_def, ← eqv.tsum_eq]
    exact tsum_congr fun K ↦ hshift i K.1 z K.2.1
  have hden : sumOutside Λ' x (fun y ↦ Real.exp (-Φ.hamiltonian Λ' y)) =
      sumOutside Λ (shift i x) (fun y ↦ Real.exp (-Φ.hamiltonian Λ y)) := by
    rw [sumOutside_eq_sum_patch, sumOutside_eq_sum_patch]
    let eζ : (Λ' → S) ≃ (Λ → S) :=
      ⟨fun ζ k ↦ ζ ⟨e k.1, Finset.mem_map_of_mem e.toEmbedding k.2⟩,
       fun η m ↦ η ⟨e.symm m.1, by
         obtain ⟨k, hk, hkm⟩ := Finset.mem_map.mp m.2; simpa [← hkm] using hk⟩,
       fun ζ ↦ funext fun m ↦ congrArg ζ (Subtype.ext (e.apply_symm_apply m.1)),
       fun _ ↦ funext fun _ ↦ by simp [e]⟩
    refine Fintype.sum_equiv eζ _ _ fun ζ ↦ ?_
    rw [hham]; refine congrArg (fun z ↦ Real.exp (-Φ.hamiltonian Λ z)) (funext fun j ↦ ?_)
    by_cases hj : j ∈ Λ
    · have hij : i + j ∈ Λ' := Finset.mem_map.mpr ⟨j, hj, rfl⟩
      simp [eζ, shift_apply, hij, hj, e]
    · have hij : i + j ∉ Λ' := fun h ↦ by
        obtain ⟨k, hk, hkj⟩ := Finset.mem_map.mp h; exact hj ((e.injective hkj) ▸ hk)
      simp [shift_apply, hij, hj]
  rw [ofPotential_phi, ofPotential_phi, hham x, hden]

end OfPotential
end Specification
end InteractionPotentials

/-! ### Specification sequences -/

section SpecSequences

/-- A specification sequence $\{\Lambda_n, f_n\}_{n=0}^\infty \subset \mathcal{C} \times B(X)$
with single-site steps $|\Lambda_n \setminus \Lambda_{n-1}| = 1$ ($\Lambda_{-1} = \emptyset$) and
positive bounded $\mathcal{B}_{\Lambda_{n-1}^c}$-measurable weights $f_n$. -/
structure SpecSeq (I S : Type*) [MeasurableSpace S] where
  /-- Expanding sequence of finite volumes $\Lambda_n \in \mathcal{C}$. -/
  Λ : ℕ → Finset I
  /-- Positive bounded weight functions $f_n \in B(X)$. -/
  f : ℕ → (I → S) → ℝ
  /-- Initial volume $\Lambda_0$ is a singleton ($\Lambda_{-1} = \emptyset$). -/
  exists_singleton_zero : ∃ i₀ : I, ∀ k : I, k ∈ Λ 0 ↔ k = i₀
  /-- Single-site growth $\Lambda_{n+1} = \Lambda_n \cup \{i\}$ with $i \notin \Lambda_n$. -/
  exists_insert_succ : ∀ n : ℕ, ∃ i ∉ Λ n, ∀ k : I, k ∈ Λ (n + 1) ↔ k = i ∨ k ∈ Λ n
  /-- Strict positivity $f_n(x) > 0$. -/
  pos : ∀ (n : ℕ) (x : I → S), 0 < f n x
  /-- Uniform boundedness $f_n \in B(X)$. -/
  bdd : ∀ n : ℕ, ∃ M : ℝ, ∀ x : I → S, |f n x| ≤ M
  /-- Product measurability of $f_0$ ($\mathcal{B}_{\emptyset^c} = \mathcal{B}$). -/
  measurable_zero : Measurable (f 0)
  /-- Boundary measurability of $f_{n+1}$ with respect to $\mathcal{B}_{\Lambda_n^c}$. -/
  measurable_succ : ∀ n : ℕ, Measurable[cylinderEvents ((Λ n : Set I)ᶜ)] (f (n + 1))

namespace SpecSeq
section Basic
variable {I S : Type*} [MeasurableSpace S] (seq : SpecSeq I S)

/-- `seq.Λ 0` equals `{i₀}` for some `i₀ : I`. -/
theorem eq_singleton_zero : ∃ i₀ : I, seq.Λ 0 = {i₀} := by
  obtain ⟨i₀, hi₀⟩ := seq.exists_singleton_zero
  exact ⟨i₀, by ext k; simp [hi₀ k]⟩
/-- Single-step inclusion `seq.Λ n ⊆ seq.Λ (n + 1)`. -/
theorem subset_succ (n : ℕ) : seq.Λ n ⊆ seq.Λ (n + 1) := by
  obtain ⟨_, _, h⟩ := seq.exists_insert_succ n
  exact fun k hk ↦ (h k).mpr (Or.inr hk)
/-- Monotonicity of `n ↦ seq.Λ n`. -/
theorem monotone_Λ : Monotone seq.Λ := monotone_nat_of_le_succ seq.subset_succ
/-- Strict monotonicity of `n ↦ seq.Λ n`. -/
theorem strictMono_Λ : StrictMono seq.Λ := strictMono_nat_of_lt_succ fun n ↦ by
  obtain ⟨i, hi, h⟩ := seq.exists_insert_succ n
  exact Finset.ssubset_iff_subset_ne.mpr
    ⟨seq.subset_succ n, fun heq ↦ hi (heq ▸ (h i).mpr (Or.inl rfl))⟩
/-- Exact cardinality `(seq.Λ n).card = n + 1`. -/
theorem card_eq (n : ℕ) : (seq.Λ n).card = n + 1 := by
  classical
  induction n with
  | zero => obtain ⟨i₀, hi₀⟩ := seq.eq_singleton_zero; simp [hi₀]
  | succ n ih =>
    obtain ⟨i, hi, h⟩ := seq.exists_insert_succ n
    have heq : seq.Λ (n + 1) = insert i (seq.Λ n) := by ext k; simp [h k]
    rw [heq, Finset.card_insert_of_notMem hi, ih]
/-- Cardinality `(seq.Λ 0).card = 1`. -/
@[simp] theorem card_zero : (seq.Λ 0).card = 1 := seq.card_eq 0
/-- Every volume `seq.Λ n` is nonempty. -/
theorem nonempty (n : ℕ) : (seq.Λ n).Nonempty :=
  Finset.card_pos.mp (by rw [seq.card_eq n]; omega)
/-- Single-site difference cardinality `|Λ_{n+1} \ Λ_n| = 1`. -/
theorem card_sdiff_succ [DecidableEq I] (n : ℕ) : (seq.Λ (n + 1) \ seq.Λ n).card = 1 := by
  obtain ⟨i, hi, h⟩ := seq.exists_insert_succ n
  rw [show seq.Λ (n + 1) \ seq.Λ n = {i} by
    ext k; simp only [Finset.mem_sdiff, h k, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right h2, fun hk ↦ ⟨Or.inl hk, hk ▸ hi⟩⟩,
    Finset.card_singleton]
/-- Nonnegativity `0 ≤ seq.f n x`. -/
theorem nonneg (n : ℕ) (x : I → S) : 0 ≤ seq.f n x := (seq.pos n x).le
/-- Nonvanishing `seq.f n x ≠ 0`. -/
theorem ne_zero (n : ℕ) (x : I → S) : seq.f n x ≠ 0 := (seq.pos n x).ne'
/-- Product measurability of `seq.f n` for every `n : ℕ`. -/
theorem measurable_f (n : ℕ) : Measurable (seq.f n) := by
  cases n with
  | zero => exact seq.measurable_zero
  | succ n => exact (seq.measurable_succ n).mono cylinderEvents_le_pi le_rfl
/-- Boundary measurability of `seq.f n` wrt `cylinderEvents ((seq.Λ m : Set I)ᶜ)` for `m < n`. -/
theorem measurable_f_of_lt {m n : ℕ} (hmn : m < n) :
    Measurable[cylinderEvents ((seq.Λ m : Set I)ᶜ)] (seq.f n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hsub : ((seq.Λ k : Set I)ᶜ) ⊆ ((seq.Λ m : Set I)ᶜ) :=
    Set.compl_subset_compl.mpr (seq.monotone_Λ (Nat.lt_succ_iff.mp hmn))
  exact (seq.measurable_succ k).mono (cylinderEvents_mono hsub) le_rfl
/-- Invariance of `seq.f n` under modifications inside `seq.Λ m` when `m < n`. -/
theorem f_eq_of_agreeOn_compl {m n : ℕ} (hmn : m < n) {x y : I → S}
    (hxy : agreeOn ((seq.Λ m : Set I)ᶜ) x y) : seq.f n x = seq.f n y :=
  eq_of_measurable_cylinderEvents_of_agreeOn (seq.measurable_f_of_lt hmn) hxy

/-- Continuity of all weight functions $f_n$ in a specification sequence. -/
def IsContinuous [TopologicalSpace S] : Prop := ∀ n : ℕ, Continuous (seq.f n)
/-- Definitional unfolding of `SpecSeq.IsContinuous`. -/
theorem isContinuous_def [TopologicalSpace S] :
    seq.IsContinuous = ∀ n : ℕ, Continuous (seq.f n) := by rfl
/-- Characterization of `SpecSeq.IsContinuous`. -/
@[simp, grind =] theorem isContinuous_iff [TopologicalSpace S] :
    seq.IsContinuous ↔ ∀ n : ℕ, Continuous (seq.f n) := Iff.rfl

end Basic

/-- Constructor for a specification sequence $\{[0, n], f_n\}_{n=0}^\infty$ on $S^{\mathbb{Z}}$. -/
def ofNatInterval {S : Type*} [MeasurableSpace S] (f : ℕ → (ℤ → S) → ℝ)
    (hpos : ∀ (n : ℕ) (x : ℤ → S), 0 < f n x)
    (hbdd : ∀ n : ℕ, ∃ M : ℝ, ∀ x : ℤ → S, |f n x| ≤ M)
    (hmeas₀ : Measurable (f 0))
    (hmeas_succ : ∀ n : ℕ,
      Measurable[cylinderEvents ((Finset.Icc (0 : ℤ) (n : ℤ) : Set ℤ)ᶜ)] (f (n + 1))) :
    SpecSeq ℤ S where
  Λ n := Finset.Icc (0 : ℤ) (n : ℤ)
  f := f
  exists_singleton_zero := ⟨0, fun k ↦ by simp⟩
  exists_insert_succ n := ⟨((n + 1 : ℕ) : ℤ), by simp, fun k ↦ by simp; omega⟩
  pos := hpos
  bdd := hbdd
  measurable_zero := hmeas₀
  measurable_succ := hmeas_succ
/-- Volume evaluation `(ofNatInterval ...).Λ n = Finset.Icc 0 n`. -/
@[simp] theorem ofNatInterval_Λ {S : Type*} [MeasurableSpace S] (f : ℕ → (ℤ → S) → ℝ)
    (hpos : ∀ (n : ℕ) (x : ℤ → S), 0 < f n x)
    (hbdd : ∀ n : ℕ, ∃ M : ℝ, ∀ x : ℤ → S, |f n x| ≤ M) (hmeas₀ : Measurable (f 0))
    (hmeas_succ : ∀ n : ℕ,
      Measurable[cylinderEvents ((Finset.Icc (0 : ℤ) (n : ℤ) : Set ℤ)ᶜ)] (f (n + 1)))
    (n : ℕ) :
    (ofNatInterval f hpos hbdd hmeas₀ hmeas_succ).Λ n = Finset.Icc (0 : ℤ) (n : ℤ) := by rfl
/-- Weight evaluation `(ofNatInterval ...).f n = f n`. -/
@[simp] theorem ofNatInterval_f {S : Type*} [MeasurableSpace S] (f : ℕ → (ℤ → S) → ℝ)
    (hpos : ∀ (n : ℕ) (x : ℤ → S), 0 < f n x)
    (hbdd : ∀ n : ℕ, ∃ M : ℝ, ∀ x : ℤ → S, |f n x| ≤ M) (hmeas₀ : Measurable (f 0))
    (hmeas_succ : ∀ n : ℕ,
      Measurable[cylinderEvents ((Finset.Icc (0 : ℤ) (n : ℤ) : Set ℤ)ᶜ)] (f (n + 1)))
    (n : ℕ) : (ofNatInterval f hpos hbdd hmeas₀ hmeas_succ).f n = f n := by rfl

section Basic
variable {I S : Type*} [MeasurableSpace S] (seq : SpecSeq I S)

/-- Normalized finite-volume weight
$(\prod_{j=0}^n f_j(x)) (\sum_{y \in [x]_{\Lambda_n^c}} \prod_{j=0}^n f_j(y))^{-1}$. -/
noncomputable def weight [Fintype S] (n : ℕ) (x : I → S) : ℝ :=
  (∏ j ∈ Finset.range (n + 1), seq.f j x) /
    sumOutside (seq.Λ n) x (fun y ↦ ∏ j ∈ Finset.range (n + 1), seq.f j y)
/-- Definitional unfolding of `SpecSeq.weight`. -/
theorem weight_def [Fintype S] (n : ℕ) (x : I → S) : seq.weight n x =
    (∏ j ∈ Finset.range (n + 1), seq.f j x) /
      sumOutside (seq.Λ n) x (fun y ↦ ∏ j ∈ Finset.range (n + 1), seq.f j y) := by rfl
/-- Strict positivity of `seq.weight n x` when $S$ is nonempty. -/
theorem weight_pos [Fintype S] [Nonempty S] (n : ℕ) (x : I → S) : 0 < seq.weight n x :=
  div_pos (Finset.prod_pos fun j _ ↦ seq.pos j x)
    (sumOutside_pos (seq.Λ n) x fun y ↦ Finset.prod_pos fun j _ ↦ seq.pos j y)
/-- Product measurability of `seq.weight n`. -/
theorem measurable_weight [Fintype S] (n : ℕ) : Measurable (seq.weight n) := by
  have hp : Measurable fun y : I → S ↦ ∏ j ∈ Finset.range (n + 1), seq.f j y :=
    Finset.measurable_prod _ fun j _ ↦ seq.measurable_f j
  exact hp.div (measurable_sumOutside (seq.Λ n) hp)
/-- Normalization `sumOutside (seq.Λ n) x (seq.weight n) = 1`. -/
theorem sumOutside_weight [Fintype S] [Nonempty S] (n : ℕ) (x : I → S) :
    sumOutside (seq.Λ n) x (seq.weight n) = 1 := by
  classical
  let P (y : I → S) := ∏ j ∈ Finset.range (n + 1), seq.f j y
  have hZ : sumOutside (seq.Λ n) x P ≠ 0 :=
    (sumOutside_pos (seq.Λ n) x fun y ↦ Finset.prod_pos fun j _ ↦ seq.pos j y).ne'
  have hsub : ∀ ζ : seq.Λ n → S, seq.weight n (patch (seq.Λ n) x ζ) =
      P (patch (seq.Λ n) x ζ) * (sumOutside (seq.Λ n) x P)⁻¹ := fun ζ ↦ by
    rw [weight_def, div_eq_mul_inv,
      sumOutside_eq_of_agreeOn_compl (agreeOn_patch_compl (seq.Λ n) x ζ)]
  rw [sumOutside_def, Finset.sum_congr rfl fun ζ _ ↦ hsub ζ, ← Finset.sum_mul,
    ← sumOutside_def (g := P), ← div_eq_mul_inv, div_self hZ]
/-- Consistency of `seq.weight` across `m ≤ n`. -/
theorem weight_consistent [Fintype S] [Nonempty S] {m n : ℕ} (hmn : m ≤ n) (x : I → S) :
    seq.weight n x = seq.weight m x * sumOutside (seq.Λ m) x (seq.weight n) := by
  refine (Specification.consistent_iff_div_patch_eq (seq.weight_pos m) (seq.weight_pos n)
    (seq.sumOutside_weight m)).mpr (fun y yStar ↦ ?_) x
  let y' := patch (seq.Λ m) y ((seq.Λ m).restrict yStar)
  have hag_m : agreeOn ((seq.Λ m : Set I)ᶜ) y' y := agreeOn_patch_compl (seq.Λ m) y _
  have hag_n : agreeOn ((seq.Λ n : Set I)ᶜ) y' y :=
    agreeOn_mono (Set.compl_subset_compl.mpr (seq.monotone_Λ hmn)) hag_m
  have hZm : sumOutside (seq.Λ m) y (fun z ↦ ∏ j ∈ Finset.range (m + 1), seq.f j z) ≠ 0 :=
    (sumOutside_pos (seq.Λ m) y fun z ↦ Finset.prod_pos fun j _ ↦ seq.pos j z).ne'
  have hZn : sumOutside (seq.Λ n) y (fun z ↦ ∏ j ∈ Finset.range (n + 1), seq.f j z) ≠ 0 :=
    (sumOutside_pos (seq.Λ n) y fun z ↦ Finset.prod_pos fun j _ ↦ seq.pos j z).ne'
  change seq.weight m y / seq.weight m y' = seq.weight n y / seq.weight n y'
  rw [weight_def, weight_def, weight_def, weight_def, sumOutside_eq_of_agreeOn_compl hag_m,
    sumOutside_eq_of_agreeOn_compl hag_n, div_div_div_cancel_right₀ hZm,
    div_div_div_cancel_right₀ hZn]
  have hsplit : ∀ z : I → S, (∏ j ∈ Finset.range (n + 1), seq.f j z) =
      (∏ j ∈ Finset.range (m + 1), seq.f j z) * ∏ j ∈ Finset.Ico (m + 1) (n + 1), seq.f j z :=
    fun z ↦ (Finset.prod_range_mul_prod_Ico _ (Nat.succ_le_succ hmn)).symm
  have htail : (∏ j ∈ Finset.Ico (m + 1) (n + 1), seq.f j y') =
      ∏ j ∈ Finset.Ico (m + 1) (n + 1), seq.f j y :=
    Finset.prod_congr rfl fun j hj ↦ seq.f_eq_of_agreeOn_compl (Finset.mem_Ico.mp hj).1 hag_m
  have htail_ne : (∏ j ∈ Finset.Ico (m + 1) (n + 1), seq.f j y) ≠ 0 :=
    (Finset.prod_pos fun j _ ↦ seq.pos j y).ne'
  rw [hsplit y, hsplit y', htail, mul_div_mul_right _ _ htail_ne]

/-- `seq.IsFor V` holds if `seq` represents `V.phi` on every volume `seq.Λ n`. -/
def IsFor [Fintype S] (V : Specification I S) : Prop :=
  ∀ (n : ℕ) (x : I → S), V.phi (seq.Λ n) x =
    (∏ j ∈ Finset.range (n + 1), seq.f j x) /
      sumOutside (seq.Λ n) x (fun y ↦ ∏ j ∈ Finset.range (n + 1), seq.f j y)
/-- Definitional unfolding of `SpecSeq.IsFor`. -/
theorem isFor_def [Fintype S] (V : Specification I S) : seq.IsFor V = ∀ (n : ℕ) (x : I → S),
    V.phi (seq.Λ n) x = (∏ j ∈ Finset.range (n + 1), seq.f j x) /
      sumOutside (seq.Λ n) x (fun y ↦ ∏ j ∈ Finset.range (n + 1), seq.f j y) := by rfl
/-- Characterization of `SpecSeq.IsFor`. -/
@[simp, grind =] theorem isFor_iff [Fintype S] (V : Specification I S) : seq.IsFor V ↔
    ∀ (n : ℕ) (x : I → S), V.phi (seq.Λ n) x = (∏ j ∈ Finset.range (n + 1), seq.f j x) /
      sumOutside (seq.Λ n) x (fun y ↦ ∏ j ∈ Finset.range (n + 1), seq.f j y) := Iff.rfl
/-- Equivalence `seq.IsFor V ↔ ∀ n x, V.phi (seq.Λ n) x = seq.weight n x`. -/
theorem isFor_iff_phi_eq_weight [Fintype S] (V : Specification I S) :
    seq.IsFor V ↔ ∀ (n : ℕ) (x : I → S), V.phi (seq.Λ n) x = seq.weight n x := by rfl

end Basic
end SpecSeq
end SpecSequences

end Papers.arxiv_2504_15750
