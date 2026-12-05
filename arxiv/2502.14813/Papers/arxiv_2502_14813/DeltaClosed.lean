module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Tent, "On universal-homogeneous
   hyperbolic graphs and spaces and their isometry groups", arXiv:2502.14813,
   https://arxiv.org/abs/2502.14813, DOI: https://doi.org/10.1112/blms.70307. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.GatedSet
public import Mathlib.Topology.Instances.Rat
import Mathlib.NumberTheory.Real.Irrational

/-!
# Strong Embeddings ($\delta$-Closed Subsets), Closure, and Strong Unions

Formalizes Section 3a (`\label{def:gated}`--`\label{lem:strong union}`) of Katrin Tent, *On
universal-homogeneous hyperbolic graphs and spaces and their isometry groups* (`arXiv:2502.14813`),
building on `PaperLib.Geometry.Metric.GatedSet`: $\delta$-closed subsets (`IsDeltaClosed`),
transitivity and singletons, binary and finite intersections, $\delta$-closure
together with a compiling rational counterexample showing infinite intersections of $0$-closed
subsets in $0$-hyperbolic `ℚ` need not be gated
(`exists_countable_isDeltaClosed_iInter_not_isGated_rat`), and the strong union lemma.

## Main declarations

- `IsDeltaClosed`, `isDeltaClosed_def`, `isDeltaClosed_iff`, `IsDeltaClosed.dist_eq_of_gt_delta`,
  `isDeltaClosed_singleton`, `isDeltaClosed_univ`, `not_isDeltaClosed_empty`,
  `isDeltaClosed_subtype_iff`, `IsDeltaClosed.trans`, `IsDeltaClosed.of_subset`
- `IsDeltaClosed.gate_mem_inter`, `IsDeltaClosed.inter_subtype`, `IsDeltaClosed.inter`,
  `IsDeltaClosed.biInter_finset`
- `deltaClosure`, `isDeltaClosed_deltaClosure_of_finite`, `isDeltaClosed_deltaClosure`
- `IsDeltaClosed.union_of_closedBall_inter`
- `isDeltaClosed_Icc_real`, `not_isDeltaClosed_pair_real`,
  `exists_countable_isDeltaClosed_iInter_not_isGated_rat`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  `\label{def:gated}`, `\label{lem:strong union}`.

## Formalization Notes

- `\label{cor:closure}` (`hyperbolicUrysohn.tex:352-354`): arbitrary infinite intersections of
  $\delta$-closed subsets in infinite $\delta$-hyperbolic spaces need not be gated, as witnessed
  by `exists_countable_isDeltaClosed_iInter_not_isGated_rat` on $0$-hyperbolic `ℚ`; `deltaClosure`
  is $\delta$-closed whenever the set is contained in a finite $\delta$-closed subset
  (`isDeltaClosed_deltaClosure_of_finite`, `isDeltaClosed_deltaClosure`).
-/

@[expose] public section

open Metric Set

namespace Papers.arxiv_2502_14813

/-! ### $\delta$-Closed Subsets, Subspaces, Intersections, Closure, and Strong Union -/

section PseudoMetricDeltaClosed

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A subset $A \subseteq X$ is *$\delta$-closed* if $A$ is gated and whenever $b_1, b_2 \notin A$
have gates $g_1, g_2$ in $A$ with $d(g_1, g_2) > \delta$,
$d(b_1, b_2) = d(b_1, g_1) + d(g_1, g_2) + d(g_2, b_2)$. -/
def IsDeltaClosed (δ : ℝ) (A : Set X) : Prop :=
  IsGated A ∧
    ∀ ⦃b₁ b₂ g₁ g₂ : X⦄, b₁ ∉ A → b₂ ∉ A → IsGate A b₁ g₁ → IsGate A b₂ g₂ →
      δ < dist g₁ g₂ → dist b₁ b₂ = dist b₁ g₁ + dist g₁ g₂ + dist g₂ b₂

lemma isDeltaClosed_def (δ : ℝ) (A : Set X) :
    IsDeltaClosed δ A =
      (IsGated A ∧
        ∀ ⦃b₁ b₂ g₁ g₂ : X⦄, b₁ ∉ A → b₂ ∉ A → IsGate A b₁ g₁ → IsGate A b₂ g₂ →
          δ < dist g₁ g₂ → dist b₁ b₂ = dist b₁ g₁ + dist g₁ g₂ + dist g₂ b₂) := rfl

@[simp, grind =] lemma isDeltaClosed_iff {δ : ℝ} {A : Set X} :
    IsDeltaClosed δ A ↔
      IsGated A ∧
        ∀ ⦃b₁ b₂ g₁ g₂ : X⦄, b₁ ∉ A → b₂ ∉ A → IsGate A b₁ g₁ → IsGate A b₂ g₂ →
          δ < dist g₁ g₂ → dist b₁ b₂ = dist b₁ g₁ + dist g₁ g₂ + dist g₂ b₂ := Iff.rfl

lemma IsDeltaClosed.isGated {δ : ℝ} {A : Set X} (hA : IsDeltaClosed δ A) : IsGated A := hA.1

lemma IsDeltaClosed.nonempty {δ : ℝ} {A : Set X} (hA : IsDeltaClosed δ A) : A.Nonempty :=
  hA.1.nonempty

/-- Monotonicity of $\delta$-closedness in $\delta$: $\delta_1 \le \delta_2$ implies
$\delta_1$-closed $\implies$ $\delta_2$-closed. -/
lemma IsDeltaClosed.mono {δ₁ δ₂ : ℝ} {A : Set X} (hδ : δ₁ ≤ δ₂) (hA : IsDeltaClosed δ₁ A) :
    IsDeltaClosed δ₂ A :=
  ⟨hA.1, fun _ _ _ _ hb₁ hb₂ hg₁ hg₂ hgt ↦ hA.2 hb₁ hb₂ hg₁ hg₂ (hδ.trans_lt hgt)⟩

/-- Universal distance decomposition for $\delta$-closed subsets: for *all* $b_1, b_2 \in X$
with gates $g_1, g_2$ in $A$ satisfying $d(g_1, g_2) > \delta$,
$d(b_1, b_2) = d(b_1, g_1) + d(g_1, g_2) + d(g_2, b_2)$. -/
theorem IsDeltaClosed.dist_eq_of_isGate {δ : ℝ} {A : Set X} (hA : IsDeltaClosed δ A)
    {b₁ b₂ g₁ g₂ : X} (hg₁ : IsGate A b₁ g₁) (hg₂ : IsGate A b₂ g₂) (hgt : δ < dist g₁ g₂) :
    dist b₁ b₂ = dist b₁ g₁ + dist g₁ g₂ + dist g₂ b₂ := by
  by_cases hb₁ : b₁ ∈ A
  · have hd₁ : dist b₁ g₁ = 0 := hg₁.dist_eq_zero_of_mem hb₁
    have hcong : dist g₂ b₁ = dist g₂ g₁ := by
      have h1 := dist_triangle g₂ g₁ b₁; have h2 := dist_triangle g₂ b₁ g₁
      rw [dist_comm g₁ b₁, hd₁, add_zero] at h1; rw [hd₁, add_zero] at h2; linarith
    rw [dist_comm b₁ b₂, hg₂.dist_eq hb₁, hcong, dist_comm g₂ g₁, hd₁, dist_comm b₂ g₂]; linarith
  · by_cases hb₂ : b₂ ∈ A
    · have hd₂ : dist b₂ g₂ = 0 := hg₂.dist_eq_zero_of_mem hb₂
      have hcong : dist g₁ b₂ = dist g₁ g₂ := by
        have h1 := dist_triangle g₁ g₂ b₂; have h2 := dist_triangle g₁ b₂ g₂
        rw [dist_comm g₂ b₂, hd₂, add_zero] at h1; rw [hd₂, add_zero] at h2; linarith
      rw [hg₁.dist_eq hb₂, hcong, dist_comm g₂ b₂, hd₂]; linarith
    · exact hA.2 hb₁ hb₂ hg₁ hg₂ hgt

/-- Universal distance decomposition via `Metric.gate`: for *all* $b_1, b_2 \in X$ with
$d(g_A(b_1), g_A(b_2)) > \delta$,
$d(b_1, b_2) = d(b_1, g_A(b_1)) + d(g_A(b_1), g_A(b_2)) + d(g_A(b_2), b_2)$. -/
theorem IsDeltaClosed.dist_eq_of_gt_delta {δ : ℝ} {A : Set X} (hA : IsDeltaClosed δ A)
    {b₁ b₂ : X} (hgt : δ < dist (gate A hA.isGated b₁) (gate A hA.isGated b₂)) :
    dist b₁ b₂ = dist b₁ (gate A hA.isGated b₁) +
      dist (gate A hA.isGated b₁) (gate A hA.isGated b₂) +
      dist (gate A hA.isGated b₂) b₂ :=
  hA.dist_eq_of_isGate (isGate_gate A hA.isGated b₁) (isGate_gate A hA.isGated b₂) hgt

/-- For $\delta \ge 0$, every singleton subset is $\delta$-closed. -/
lemma isDeltaClosed_singleton {δ : ℝ} (hδ : 0 ≤ δ) (a : X) : IsDeltaClosed δ ({a} : Set X) := by
  refine ⟨isGated_singleton a, fun _ _ g₁ g₂ _ _ hg₁ hg₂ hgt ↦ ?_⟩
  rw [mem_singleton_iff.mp hg₁.mem, mem_singleton_iff.mp hg₂.mem, dist_self] at hgt
  exact False.elim (hgt.not_ge hδ)

/-- In any nonempty pseudometric space, `Set.univ` is $\delta$-closed for every $\delta$. -/
lemma isDeltaClosed_univ [Nonempty X] (δ : ℝ) : IsDeltaClosed δ (Set.univ : Set X) :=
  ⟨isGated_univ, fun _ _ _ _ hb₁ ↦ False.elim (hb₁ (mem_univ _))⟩

lemma not_isDeltaClosed_empty (δ : ℝ) : ¬ IsDeltaClosed δ (∅ : Set X) :=
  fun h ↦ not_isGated_empty h.isGated

/-- Images of $\delta$-closed subsets under isometric equivalences are $\delta$-closed. -/
lemma IsDeltaClosed.image_isometryEquiv {δ : ℝ} {A : Set X}
    (hA : IsDeltaClosed δ A) (e : X ≃ᵢ Y) : IsDeltaClosed δ (e '' A) := by
  refine ⟨hA.isGated.image_isometryEquiv e, fun y₁ y₂ p₁ p₂ hy₁ hy₂ hp₁ hp₂ hgt ↦ ?_⟩
  have hb₁ : e.symm y₁ ∉ A := fun h ↦ hy₁ ⟨e.symm y₁, h, e.apply_symm_apply y₁⟩
  have hb₂ : e.symm y₂ ∉ A := fun h ↦ hy₂ ⟨e.symm y₂, h, e.apply_symm_apply y₂⟩
  have hg₁ : IsGate A (e.symm y₁) (e.symm p₁) := by
    rwa [← isGate_image_isometryEquiv_iff e, e.apply_symm_apply, e.apply_symm_apply]
  have hg₂ : IsGate A (e.symm y₂) (e.symm p₂) := by
    rwa [← isGate_image_isometryEquiv_iff e, e.apply_symm_apply, e.apply_symm_apply]
  simpa only [e.symm.dist_eq] using hA.2 hb₁ hb₂ hg₁ hg₂ (by rwa [e.symm.dist_eq])

/-- Preimages of $\delta$-closed subsets under isometric equivalences are $\delta$-closed. -/
lemma IsDeltaClosed.preimage_isometryEquiv {δ : ℝ} {B : Set Y}
    (hB : IsDeltaClosed δ B) (e : X ≃ᵢ Y) : IsDeltaClosed δ (e ⁻¹' B) := by
  rw [← e.image_symm]; exact hB.image_isometryEquiv e.symm

lemma isDeltaClosed_image_isometryEquiv_iff {δ : ℝ} {A : Set X} (e : X ≃ᵢ Y) :
    IsDeltaClosed δ (e '' A) ↔ IsDeltaClosed δ A :=
  ⟨fun h ↦ by
      have := h.image_isometryEquiv e.symm
      rwa [← image_comp, show (e.symm ∘ e) = id from funext e.symm_apply_apply, image_id] at this,
    fun h ↦ h.image_isometryEquiv e⟩

/-- Subspace characterization of $\delta$-closedness for $A \subseteq B$. -/
theorem isDeltaClosed_subtype_iff {δ : ℝ} {A B : Set X} (hAB : A ⊆ B) :
    IsDeltaClosed δ ((Subtype.val : B → X) ⁻¹' A) ↔
      (A.Nonempty ∧ ∀ b ∈ B, ∃ g : X, IsGate A b g) ∧
      ∀ ⦃b₁ b₂ g₁ g₂ : X⦄, b₁ ∈ B → b₂ ∈ B → b₁ ∉ A → b₂ ∉ A →
        IsGate A b₁ g₁ → IsGate A b₂ g₂ → δ < dist g₁ g₂ →
        dist b₁ b₂ = dist b₁ g₁ + dist g₁ g₂ + dist g₂ b₂ := by
  rw [isDeltaClosed_iff, isGated_subtype_iff hAB]
  refine and_congr_right fun _ ↦ ⟨fun h b₁ b₂ g₁ g₂ hb₁ hb₂ hna₁ hna₂ hg₁ hg₂ hgt ↦ ?_,
    fun h b₁ b₂ g₁ g₂ hna₁ hna₂ hg₁ hg₂ hgt ↦ ?_⟩
  · exact h (b₁ := ⟨b₁, hb₁⟩) (b₂ := ⟨b₂, hb₂⟩) (g₁ := ⟨g₁, hAB hg₁.mem⟩) (g₂ := ⟨g₂, hAB hg₂.mem⟩)
      hna₁ hna₂ ((isGate_subtype_iff hAB).mpr hg₁) ((isGate_subtype_iff hAB).mpr hg₂) hgt
  · exact h b₁.2 b₂.2 hna₁ hna₂ ((isGate_subtype_iff hAB).mp hg₁)
      ((isGate_subtype_iff hAB).mp hg₂) hgt

/-- If $A \subseteq B$ and $A$ is $\delta$-closed in $X$, then $A$ is $\delta$-closed in the
subspace $B$. -/
theorem IsDeltaClosed.of_subset {δ : ℝ} {A B : Set X} (hAB : A ⊆ B) (hA : IsDeltaClosed δ A) :
    IsDeltaClosed δ ((Subtype.val : B → X) ⁻¹' A) :=
  (isDeltaClosed_subtype_iff hAB).mpr
    ⟨⟨hA.nonempty, fun b _ ↦ hA.isGated.2 b⟩,
      fun _ _ _ _ _ _ hna₁ hna₂ hg₁ hg₂ hgt ↦ hA.2 hna₁ hna₂ hg₁ hg₂ hgt⟩

/-- Transitivity of $\delta$-closedness: if $A \subseteq B$, $A$ is $\delta$-closed in $B$, and
$B$ is $\delta$-closed in $X$, then $A$ is $\delta$-closed in $X$. -/
theorem IsDeltaClosed.trans {δ : ℝ} {A B : Set X} (hAB : A ⊆ B)
    (hA : IsDeltaClosed δ ((Subtype.val : B → X) ⁻¹' A)) (hB : IsDeltaClosed δ B) :
    IsDeltaClosed δ A := by
  refine ⟨hA.isGated.trans hAB hB.isGated, fun x₁ x₂ a₁ a₂ _ _ ha₁ ha₂ hgt ↦ ?_⟩
  let b₁ : B := ⟨gate B hB.isGated x₁, gate_mem B hB.isGated x₁⟩
  let b₂ : B := ⟨gate B hB.isGated x₂, gate_mem B hB.isGated x₂⟩
  have hgate_sub : ∀ (x a : X) (b : B), IsGate B x b.1 → (hxa : IsGate A x a) →
      IsGate ((Subtype.val : B → X) ⁻¹' A) b ⟨a, hAB hxa.mem⟩ := by
    intro x a b hxb hxa
    obtain ⟨a', ha'⟩ := hA.isGated.2 b
    have hxa' : IsGate A x a'.1 := ⟨ha'.mem, fun c hc ↦ by
      linarith [hxb.dist_eq (hAB hc), hxb.dist_eq (hAB ha'.mem),
        ((isGate_subtype_iff hAB).mp ha').dist_eq hc]⟩
    exact ha'.of_dist_eq_zero hxa.mem (hxa'.dist_eq_zero_of_isGate hxa)
  have hb₁b₂ : dist b₁.1 b₂.1 = dist b₁.1 a₁ + dist a₁ a₂ + dist a₂ b₂.1 :=
    hA.dist_eq_of_isGate (hgate_sub x₁ a₁ b₁ (isGate_gate B hB.isGated x₁) ha₁)
      (hgate_sub x₂ a₂ b₂ (isGate_gate B hB.isGated x₂) ha₂) hgt
  have hgtB : δ < dist b₁.1 b₂.1 := by
    linarith [dist_nonneg (x := b₁.1) (y := a₁), dist_nonneg (x := a₂) (y := b₂.1)]
  have hx₁x₂ := hB.dist_eq_of_isGate (isGate_gate B hB.isGated x₁)
    (isGate_gate B hB.isGated x₂) hgtB
  have hxa₁ := (isGate_gate B hB.isGated x₁).dist_eq (hAB ha₁.mem)
  have hxa₂ := (isGate_gate B hB.isGated x₂).dist_eq (hAB ha₂.mem)
  rw [dist_comm x₂ a₂, dist_comm x₂ b₂.1, dist_comm b₂.1 a₂] at hxa₂
  linarith

end PseudoMetricDeltaClosed

section MetricDeltaClosed

variable {X : Type*} [MetricSpace X]

lemma IsDeltaClosed.isClosed {δ : ℝ} {A : Set X} (hA : IsDeltaClosed δ A) : IsClosed A :=
  hA.isGated.isClosed

lemma IsDeltaClosed.isMetricConvex {δ : ℝ} {A : Set X} (hA : IsDeltaClosed δ A) :
    IsMetricConvex A := hA.isGated.isMetricConvex

/-- If $A, B$ are $\delta$-closed with nonempty intersection and $b \in B$, then the $A$-gate
of $b$ belongs to $A \cap B$. -/
theorem IsDeltaClosed.gate_mem_inter {δ : ℝ} {A B : Set X}
    (hA : IsDeltaClosed δ A) (hB : IsDeltaClosed δ B)
    (hAB : (A ∩ B).Nonempty) {b : X} (hb : b ∈ B) : gate A hA.isGated b ∈ A ∩ B :=
  hA.isGated.gate_mem_inter hB.isGated hAB hb

/-- If $A, B$ are $\delta$-closed with nonempty intersection, then $A \cap B$ is $\delta$-closed
inside the subspace $B$. -/
theorem IsDeltaClosed.inter_subtype {δ : ℝ} {A B : Set X}
    (hA : IsDeltaClosed δ A) (hB : IsDeltaClosed δ B) (hAB : (A ∩ B).Nonempty) :
    IsDeltaClosed δ ((Subtype.val : B → X) ⁻¹' (A ∩ B)) := by
  rw [isDeltaClosed_subtype_iff inter_subset_right]
  have hgate_inter : ∀ b ∈ B, IsGate (A ∩ B) b (gate A hA.isGated b) := fun b hb ↦
    ⟨hA.gate_mem_inter hB hAB hb, fun c hc ↦ dist_eq_dist_gate_add A hA.isGated b hc.1⟩
  refine ⟨⟨hAB, fun b hb ↦ ⟨gate A hA.isGated b, hgate_inter b hb⟩⟩,
    fun b₁ b₂ g₁ g₂ hb₁ hb₂ hna₁ hna₂ hg₁ hg₂ hgt ↦ ?_⟩
  have heq₁ : g₁ = gate A hA.isGated b₁ := hg₁.unique (hgate_inter b₁ hb₁)
  have heq₂ : g₂ = gate A hA.isGated b₂ := hg₂.unique (hgate_inter b₂ hb₂)
  subst heq₁; subst heq₂
  exact hA.2 (fun h ↦ hna₁ ⟨h, hb₁⟩) (fun h ↦ hna₂ ⟨h, hb₂⟩)
    (isGate_gate A hA.isGated b₁) (isGate_gate A hA.isGated b₂) hgt

/-- Nonempty intersection of two $\delta$-closed subsets of a metric space is $\delta$-closed. -/
theorem IsDeltaClosed.inter {δ : ℝ} {A B : Set X}
    (hA : IsDeltaClosed δ A) (hB : IsDeltaClosed δ B) (hAB : (A ∩ B).Nonempty) :
    IsDeltaClosed δ (A ∩ B) :=
  (hA.inter_subtype hB hAB).trans inter_subset_right hB

/-- Nonempty finite intersection of $\delta$-closed subsets is $\delta$-closed. -/
theorem IsDeltaClosed.biInter_finset {ι : Type*} {δ : ℝ} {s : Finset ι} (hs : s.Nonempty)
    {F : ι → Set X} (hF : ∀ i ∈ s, IsDeltaClosed δ (F i))
    (hne : (⋂ i ∈ s, F i).Nonempty) : IsDeltaClosed δ (⋂ i ∈ s, F i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.mem_singleton, iInter_iInter_eq_left] using
      hF a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have hsplit : (⋂ i ∈ Finset.cons a t hat, F i) = F a ∩ ⋂ i ∈ t, F i := by
      ext x; simp only [Finset.mem_cons, mem_iInter, mem_inter_iff]
      exact ⟨fun h ↦ ⟨h a (Or.inl rfl), fun i hi ↦ h i (Or.inr hi)⟩,
        fun ⟨ha, ht'⟩ i hi ↦ hi.elim (fun hia ↦ hia ▸ ha) (ht' i)⟩
    rw [hsplit] at hne ⊢
    exact (hF a (Finset.mem_cons_self a t)).inter
      (ih (fun i hi ↦ hF i (Finset.mem_cons.mpr (Or.inr hi))) (hne.mono inter_subset_right)) hne

/-- The *$\delta$-closure* of $S \subseteq X$ is the intersection of all $\delta$-closed
subsets containing $S$. -/
def deltaClosure (δ : ℝ) (S : Set X) : Set X :=
  ⋂ B ∈ {B : Set X | IsDeltaClosed δ B ∧ S ⊆ B}, B

lemma deltaClosure_def (δ : ℝ) (S : Set X) :
    deltaClosure δ S = ⋂ B ∈ {B : Set X | IsDeltaClosed δ B ∧ S ⊆ B}, B := rfl

@[simp, grind =] lemma mem_deltaClosure_iff {δ : ℝ} {S : Set X} {x : X} :
    x ∈ deltaClosure δ S ↔ ∀ B : Set X, IsDeltaClosed δ B → S ⊆ B → x ∈ B := by
  simp only [deltaClosure, mem_iInter, mem_ofPred_eq, and_imp]

lemma subset_deltaClosure (δ : ℝ) (S : Set X) : S ⊆ deltaClosure δ S :=
  fun _ hx ↦ mem_deltaClosure_iff.mpr fun _ _ hSB ↦ hSB hx

lemma deltaClosure_subset {δ : ℝ} {S B : Set X} (hB : IsDeltaClosed δ B) (hSB : S ⊆ B) :
    deltaClosure δ S ⊆ B :=
  fun _ hx ↦ mem_deltaClosure_iff.mp hx B hB hSB

lemma deltaClosure_mono {δ : ℝ} {S₁ S₂ : Set X} (h : S₁ ⊆ S₂) :
    deltaClosure δ S₁ ⊆ deltaClosure δ S₂ :=
  fun _ hx ↦ mem_deltaClosure_iff.mpr fun B hB hS₂B ↦
    mem_deltaClosure_iff.mp hx B hB (h.trans hS₂B)

lemma IsDeltaClosed.deltaClosure_eq {δ : ℝ} {A : Set X} (hA : IsDeltaClosed δ A) :
    deltaClosure δ A = A :=
  Subset.antisymm (deltaClosure_subset hA Subset.rfl) (subset_deltaClosure δ A)

/-- If a nonempty subset $S \subseteq X$ lies inside some finite $\delta$-closed subset $B$,
then its $\delta$-closure is $\delta$-closed, finite, and the least $\delta$-closed superset
of $S$. -/
theorem isDeltaClosed_deltaClosure_of_finite {δ : ℝ} {S : Set X} (hS : S.Nonempty)
    (hfin : ∃ B : Set X, B.Finite ∧ IsDeltaClosed δ B ∧ S ⊆ B) :
    IsDeltaClosed δ (deltaClosure δ S) ∧ (deltaClosure δ S).Finite := by
  classical
  obtain ⟨B₀, hB₀_fin, hB₀_dc, hSB₀⟩ := hfin
  let 𝒢 : Set (Set X) := {C : Set X | ∃ B : Set X, IsDeltaClosed δ B ∧ S ⊆ B ∧ C = B₀ ∩ B}
  have h𝒢_fin : 𝒢.Finite :=
    hB₀_fin.finite_subsets.subset (by rintro C ⟨_, _, _, rfl⟩; exact inter_subset_left)
  have h𝒢_ne : 𝒢.Nonempty := ⟨B₀, B₀, hB₀_dc, hSB₀, (inter_self B₀).symm⟩
  have h𝒢_dc : ∀ C ∈ h𝒢_fin.toFinset, IsDeltaClosed δ C := by
    intro C hC
    obtain ⟨B, hB_dc, hSB, rfl⟩ := h𝒢_fin.mem_toFinset.mp hC
    exact hB₀_dc.inter hB_dc (hS.mono (subset_inter hSB₀ hSB))
  have hEq : (⋂ C ∈ h𝒢_fin.toFinset, C) = deltaClosure δ S := by
    ext x
    simp only [mem_iInter, h𝒢_fin.mem_toFinset, mem_deltaClosure_iff]
    refine ⟨fun h B hB hSB ↦ (h (B₀ ∩ B) ⟨B, hB, hSB, rfl⟩).2, fun h C hC ↦ ?_⟩
    obtain ⟨B, hB, hSB, rfl⟩ := hC
    exact ⟨h B₀ hB₀_dc hSB₀, h B hB hSB⟩
  refine ⟨?_, hB₀_fin.subset (deltaClosure_subset hB₀_dc hSB₀)⟩
  rw [← hEq]
  exact IsDeltaClosed.biInter_finset (h𝒢_fin.toFinset_nonempty.mpr h𝒢_ne) h𝒢_dc
    (hEq ▸ hS.mono (subset_deltaClosure δ S))

/-- Uniqueness of the $\delta$-closure as the least $\delta$-closed superset of $S$. -/
lemma eq_deltaClosure_of_least {δ : ℝ} {S C : Set X} (hC : IsDeltaClosed δ C) (hSC : S ⊆ C)
    (hleast : ∀ B : Set X, IsDeltaClosed δ B → S ⊆ B → C ⊆ B) : C = deltaClosure δ S :=
  Subset.antisymm (fun _ hx ↦ mem_deltaClosure_iff.mpr fun B hB hSB ↦ hleast B hB hSB hx)
    (deltaClosure_subset hC hSC)

/-- In a finite metric space, the $\delta$-closure of every nonempty subset is $\delta$-closed. -/
theorem isDeltaClosed_deltaClosure [Finite X] {δ : ℝ} {S : Set X} (hS : S.Nonempty) :
    IsDeltaClosed δ (deltaClosure δ S) := by
  have : Nonempty X := ⟨hS.some⟩
  exact (isDeltaClosed_deltaClosure_of_finite hS
    ⟨Set.univ, Set.toFinite Set.univ, isDeltaClosed_univ δ, subset_univ S⟩).1

/-- Strong union theorem for $\delta$-closed subsets: if $A, B \subseteq X$ are $\delta$-closed
with nonempty intersection and every $y \in A \cup B$ within distance $\delta$ of $A \cap B$ lies
in $A \cap B$, then $A \cup B$ is $\delta$-closed. -/
theorem IsDeltaClosed.union_of_closedBall_inter {δ : ℝ} {A B : Set X}
    (hA : IsDeltaClosed δ A) (hB : IsDeltaClosed δ B) (hAB : (A ∩ B).Nonempty)
    (hsep : ∀ y ∈ A ∪ B, (∃ c ∈ A ∩ B, dist y c ≤ δ) → y ∈ A ∩ B) :
    IsDeltaClosed δ (A ∪ B) := by
  have hgt_left : ∀ ⦃a : X⦄, a ∈ A → a ∉ B → ∀ c ∈ B, δ < dist a c := by
    intro a haA haB c hcB
    let ca := gate B hB.isGated a
    have hca : ca ∈ A ∩ B := (hB.gate_mem_inter hA (inter_comm A B ▸ hAB) haA).symm
    have hlt : δ < dist a ca := by
      by_contra hle; exact haB (hsep a (Or.inl haA) ⟨ca, hca, not_lt.mp hle⟩).2
    exact hlt.trans_le (dist_gate_le B hB.isGated a hcB)
  have hgt_right : ∀ ⦃b : X⦄, b ∈ B → b ∉ A → ∀ c ∈ A, δ < dist b c := by
    intro b hbB hbA c hcA
    let cb := gate A hA.isGated b
    have hcb : cb ∈ A ∩ B := hA.gate_mem_inter hB hAB hbB
    have hlt : δ < dist b cb := by
      by_contra hle; exact hbA (hsep b (Or.inr hbB) ⟨cb, hcb, not_lt.mp hle⟩).1
    exact hlt.trans_le (dist_gate_le A hA.isGated b hcA)
  have hgate_A : ∀ x : X, gate A hA.isGated x ∉ B → IsGate (A ∪ B) x (gate A hA.isGated x) := by
    intro x hgA_notB
    set gA := gate A hA.isGated x
    have hgA_mem : gA ∈ A := gate_mem A hA.isGated x
    refine ⟨Or.inl hgA_mem, fun y hy ↦ ?_⟩
    rcases hy with hyA | hyB
    · exact dist_eq_dist_gate_add A hA.isGated x hyA
    · have hgy := hA.gate_mem_inter hB hAB hyB
      have hxy := hA.dist_eq_of_gt_delta (b₁ := x) (b₂ := y) (hgt_left hgA_mem hgA_notB _ hgy.2)
      have hy_gA := dist_eq_dist_gate_add A hA.isGated y hgA_mem
      rw [dist_comm y gA, dist_comm y (gate A hA.isGated y),
        dist_comm (gate A hA.isGated y) gA] at hy_gA
      linarith
  have hgate_B : ∀ x : X, gate B hB.isGated x ∉ A → IsGate (A ∪ B) x (gate B hB.isGated x) := by
    intro x hgB_notA
    set gB := gate B hB.isGated x
    have hgB_mem : gB ∈ B := gate_mem B hB.isGated x
    refine ⟨Or.inr hgB_mem, fun y hy ↦ ?_⟩
    rcases hy with hyA | hyB
    · have hgy := (hB.gate_mem_inter hA (inter_comm A B ▸ hAB) hyA).symm
      have hxy := hB.dist_eq_of_gt_delta (b₁ := x) (b₂ := y) (hgt_right hgB_mem hgB_notA _ hgy.1)
      have hy_gB := dist_eq_dist_gate_add B hB.isGated y hgB_mem
      rw [dist_comm y gB, dist_comm y (gate B hB.isGated y),
        dist_comm (gate B hB.isGated y) gB] at hy_gB
      linarith
    · exact dist_eq_dist_gate_add B hB.isGated x hyB
  have hgated : IsGated (A ∪ B) := by
    refine ⟨hA.nonempty.mono subset_union_left, fun x ↦ ?_⟩
    by_cases h1 : gate A hA.isGated x ∉ B
    · exact ⟨gate A hA.isGated x, hgate_A x h1⟩
    · by_cases h2 : gate B hB.isGated x ∉ A
      · exact ⟨gate B hB.isGated x, hgate_B x h2⟩
      · push Not at h1 h2
        have hnn : 0 ≤ dist (gate A hA.isGated x) (gate B hB.isGated x) := dist_nonneg
        have d1 := dist_eq_dist_gate_add A hA.isGated x h2
        have d2 := dist_eq_dist_gate_add B hB.isGated x h1
        rw [dist_comm (gate B hB.isGated x) (gate A hA.isGated x)] at d2
        have heq : gate A hA.isGated x = gate B hB.isGated x :=
          eq_of_dist_eq_zero (by linarith)
        refine ⟨gate A hA.isGated x, Or.inl (gate_mem A hA.isGated x), fun y hy ↦ ?_⟩
        rcases hy with hyA | hyB
        · exact dist_eq_dist_gate_add A hA.isGated x hyA
        · rw [heq]; exact dist_eq_dist_gate_add B hB.isGated x hyB
  have hcross : ∀ ⦃x₁ x₂ g₁ g₂ : X⦄, x₁ ∉ A ∪ B → x₂ ∉ A ∪ B →
      IsGate (A ∪ B) x₁ g₁ → IsGate (A ∪ B) x₂ g₂ → g₁ ∈ A → g₁ ∉ B → g₂ ∈ B →
      dist x₁ x₂ = dist x₁ g₁ + dist g₁ g₂ + dist g₂ x₂ := by
    intro x₁ x₂ g₁ g₂ hx₁ hx₂ hg₁ hg₂ hg₁A hg₁nB hg₂B
    let c₂ := gate A hA.isGated g₂
    have hc₂ : c₂ ∈ A ∩ B := hA.gate_mem_inter hB hAB hg₂B
    have hx₂_c₂ : IsGate A x₂ c₂ := ⟨hc₂.1, fun a ha ↦ by
      linarith [hg₂.dist_eq (Or.inl ha), hg₂.dist_eq (Or.inl hc₂.1),
        dist_eq_dist_gate_add A hA.isGated g₂ ha]⟩
    have hx₁x₂ := hA.2 (fun h ↦ hx₁ (Or.inl h)) (fun h ↦ hx₂ (Or.inl h))
      ⟨hg₁A, fun a ha ↦ hg₁.dist_eq (Or.inl ha)⟩ hx₂_c₂ (hgt_left hg₁A hg₁nB c₂ hc₂.2)
    have hc₂x₂ := hg₂.dist_eq (Or.inl hc₂.1)
    have hg₂g₁ := dist_eq_dist_gate_add A hA.isGated g₂ hg₁A
    rw [dist_comm x₂ c₂, dist_comm x₂ g₂, dist_comm g₂ c₂] at hc₂x₂
    rw [dist_comm g₂ g₁, dist_comm g₂ c₂, dist_comm c₂ g₁] at hg₂g₁
    linarith
  refine ⟨hgated, fun x₁ x₂ g₁ g₂ hx₁ hx₂ hg₁ hg₂ hgt ↦ ?_⟩
  by_cases hg₁A : g₁ ∈ A
  · by_cases hg₂A : g₂ ∈ A
    · exact hA.2 (fun h ↦ hx₁ (Or.inl h)) (fun h ↦ hx₂ (Or.inl h))
        ⟨hg₁A, fun a ha ↦ hg₁.dist_eq (Or.inl ha)⟩
        ⟨hg₂A, fun a ha ↦ hg₂.dist_eq (Or.inl ha)⟩ hgt
    · have hg₂B : g₂ ∈ B := hg₂.mem.resolve_left hg₂A
      by_cases hg₁B : g₁ ∈ B
      · exact hB.2 (fun h ↦ hx₁ (Or.inr h)) (fun h ↦ hx₂ (Or.inr h))
          ⟨hg₁B, fun b hb ↦ hg₁.dist_eq (Or.inr hb)⟩
          ⟨hg₂B, fun b hb ↦ hg₂.dist_eq (Or.inr hb)⟩ hgt
      · exact hcross hx₁ hx₂ hg₁ hg₂ hg₁A hg₁B hg₂B
  · have hg₁B : g₁ ∈ B := hg₁.mem.resolve_left hg₁A
    by_cases hg₂B : g₂ ∈ B
    · exact hB.2 (fun h ↦ hx₁ (Or.inr h)) (fun h ↦ hx₂ (Or.inr h))
        ⟨hg₁B, fun b hb ↦ hg₁.dist_eq (Or.inr hb)⟩
        ⟨hg₂B, fun b hb ↦ hg₂.dist_eq (Or.inr hb)⟩ hgt
    · have hg₂A : g₂ ∈ A := hg₂.mem.resolve_right hg₂B
      have hsym := hcross hx₂ hx₁ hg₂ hg₁ hg₂A hg₂B hg₁B
      rw [dist_comm x₂ x₁, dist_comm x₂ g₂, dist_comm g₂ g₁, dist_comm g₁ x₁] at hsym
      linarith

end MetricDeltaClosed

/-! ### Concrete Positive and Negative Witnesses on $\mathbb{R}$ and $\mathbb{Q}$ -/

section Witnesses

/-- Every nonempty closed interval $[a, b] \subseteq \mathbb{R}$ is $\delta$-closed for every
$\delta \ge 0$. -/
theorem isDeltaClosed_Icc_real {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ) :
    IsDeltaClosed δ (Set.Icc a b) := by
  have h0 : IsDeltaClosed 0 (Set.Icc a b) := by
    have hgateL : ∀ x : ℝ, x < a → IsGate (Set.Icc a b) x a := fun x hx ↦
      ⟨⟨le_rfl, hab⟩, fun y hy ↦ by
        simp only [Real.dist_eq, abs_of_neg (sub_neg.mpr (hx.trans_le hy.1)),
          abs_of_neg (sub_neg.mpr hx), abs_of_nonpos (sub_nonpos.mpr hy.1)]; ring⟩
    have hgateR : ∀ x : ℝ, b < x → IsGate (Set.Icc a b) x b := fun x hx ↦
      ⟨⟨hab, le_rfl⟩, fun y hy ↦ by
        simp only [Real.dist_eq, abs_of_pos (sub_pos.mpr (hy.2.trans_lt hx)),
          abs_of_pos (sub_pos.mpr hx), abs_of_nonneg (sub_nonneg.mpr hy.2)]; ring⟩
    refine ⟨⟨⟨a, le_rfl, hab⟩, fun x ↦ ?_⟩, fun x₁ x₂ g₁ g₂ hx₁ hx₂ hg₁ hg₂ hgt ↦ ?_⟩
    · by_cases h1 : x < a
      · exact ⟨a, hgateL x h1⟩
      · by_cases h2 : b < x
        · exact ⟨b, hgateR x h2⟩
        · exact ⟨x, isGate_self_of_mem ⟨not_lt.mp h1, not_lt.mp h2⟩⟩
    · have hcase : ∀ x g : ℝ, x ∉ Set.Icc a b → IsGate (Set.Icc a b) x g →
          (x < a ∧ g = a) ∨ (b < x ∧ g = b) := fun x g hx hg ↦
        (lt_or_ge x a).elim (fun hxa ↦ Or.inl ⟨hxa, hg.unique (hgateL x hxa)⟩) fun hax ↦
          let hbx : b < x := by by_contra hle; exact hx ⟨hax, not_lt.mp hle⟩
          Or.inr ⟨hbx, hg.unique (hgateR x hbx)⟩
      rcases hcase x₁ g₁ hx₁ hg₁ with ⟨hx₁a, rfl⟩ | ⟨hbx₁, rfl⟩ <;>
      rcases hcase x₂ g₂ hx₂ hg₂ with ⟨hx₂a, rfl⟩ | ⟨hbx₂, rfl⟩
      · rw [dist_self] at hgt; exact False.elim (lt_irrefl 0 hgt)
      · simp only [Real.dist_eq, abs_of_neg (sub_neg.mpr (hx₁a.trans (hab.trans_lt hbx₂))),
          abs_of_neg (sub_neg.mpr hx₁a), abs_of_nonpos (sub_nonpos.mpr hab),
          abs_of_neg (sub_neg.mpr hbx₂)]; ring
      · simp only [Real.dist_eq, abs_of_pos (sub_pos.mpr (hx₂a.trans (hab.trans_lt hbx₁))),
          abs_of_pos (sub_pos.mpr hbx₁), abs_of_nonneg (sub_nonneg.mpr hab),
          abs_of_pos (sub_pos.mpr hx₂a)]; ring
      · rw [dist_self] at hgt; exact False.elim (lt_irrefl 0 hgt)
  exact h0.mono hδ

/-- Negative witness on $\mathbb{R}$: $\{0, 2\} \subseteq \mathbb{R}$ is not gated (at $1$). -/
theorem not_isGated_pair_real : ¬ IsGated ({0, 2} : Set ℝ) := by
  intro h; obtain ⟨g, hg⟩ := h.2 (1 : ℝ)
  rcases hg.mem with rfl | h2
  · have hEq := hg.dist_eq (a := (2 : ℝ)) (Or.inr rfl); norm_num [Real.dist_eq] at hEq
  · rw [mem_singleton_iff] at h2; subst h2
    have hEq := hg.dist_eq (a := (0 : ℝ)) (Or.inl rfl); norm_num [Real.dist_eq] at hEq

/-- Negative witness on $\mathbb{R}$: $\{0, 2\} \subseteq \mathbb{R}$ is not $\delta$-closed for
any $\delta \in \mathbb{R}$. -/
theorem not_isDeltaClosed_pair_real (δ : ℝ) : ¬ IsDeltaClosed δ ({0, 2} : Set ℝ) :=
  fun h ↦ not_isGated_pair_real h.isGated

/-- Negative witness on $\mathbb{Q}$: a decreasing sequence of $0$-closed rays in $\mathbb{Q}$
whose intersection $\{q \in \mathbb{Q} \mid 2 < q^2 \wedge 0 < q\}$ is nonempty yet not gated. -/
theorem exists_countable_isDeltaClosed_iInter_not_isGated_rat :
    ∃ A : ℕ → Set ℚ, Antitone A ∧ (∀ n, IsDeltaClosed 0 (A n)) ∧
      (⋂ n, A n) = {q : ℚ | 2 < (q : ℝ) ^ 2 ∧ 0 < q} ∧
      (⋂ n, A n).Nonempty ∧ ¬ IsGated (⋂ n, A n) := by
  let s : ℕ → ℚ := fun n ↦ (Nat.floor (Real.sqrt 2 * (2 : ℝ) ^ n) : ℚ) / (2 : ℚ) ^ n
  let A : ℕ → Set ℚ := fun n ↦ Set.Ici (s n)
  have hs_mono : Monotone s := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    dsimp only [s]
    have hpow : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
    rw [show (2 : ℚ) ^ (n + 1) = 2 * (2 : ℚ) ^ n by ring, ← div_div,
      div_le_div_iff_of_pos_right hpow, le_div_iff₀ (by norm_num : (0 : ℚ) < 2)]
    have hfl : (Nat.floor (Real.sqrt 2 * (2 : ℝ) ^ n) : ℝ) ≤ Real.sqrt 2 * (2 : ℝ) ^ n :=
      Nat.floor_le (by positivity)
    have hnat : 2 * Nat.floor (Real.sqrt 2 * (2 : ℝ) ^ n) ≤
        Nat.floor (Real.sqrt 2 * (2 : ℝ) ^ (n + 1)) :=
      Nat.le_floor (by push_cast; rw [pow_succ]; linarith)
    exact_mod_cast (by linarith : Nat.floor (Real.sqrt 2 * (2 : ℝ) ^ n) * 2 ≤
      Nat.floor (Real.sqrt 2 * (2 : ℝ) ^ (n + 1)))
  have hs_lt : ∀ n : ℕ, (s n : ℝ) < Real.sqrt 2 := fun n ↦
    lt_of_le_of_ne (by
      dsimp only [s]; push_cast
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
      exact Nat.floor_le (by positivity))
      fun heq ↦ irrational_sqrt_two ⟨s n, heq⟩
  have hlt_s_add : ∀ n : ℕ, Real.sqrt 2 < (s n : ℝ) + 1 / (2 : ℝ) ^ n := fun n ↦ by
    dsimp only [s]; push_cast
    rw [← add_div, lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
    exact Nat.lt_floor_add_one _
  have hIci_dc : ∀ c : ℚ, IsDeltaClosed 0 (Set.Ici c) := fun c ↦ by
    have hgate_lt : ∀ b : ℚ, b < c → IsGate (Set.Ici c) b c := fun b hbc ↦
      ⟨self_mem_Ici, fun a ha ↦ by
        have hbc' : (b : ℝ) < (c : ℝ) := by exact_mod_cast hbc
        have hca' : (c : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
        simp only [Rat.dist_eq, abs_of_neg (sub_neg.mpr (hbc'.trans_le hca')),
          abs_of_neg (sub_neg.mpr hbc'), abs_of_nonpos (sub_nonpos.mpr hca')]; ring⟩
    refine ⟨⟨⟨c, self_mem_Ici⟩, fun b ↦ ?_⟩, fun b₁ b₂ g₁ g₂ hb₁ hb₂ hg₁ hg₂ hgt ↦ ?_⟩
    · exact (le_or_gt c b).elim (fun h ↦ ⟨b, isGate_self_of_mem h⟩) (fun h ↦ ⟨c, hgate_lt b h⟩)
    · rw [hg₁.unique (hgate_lt b₁ (not_le.mp hb₁)),
        hg₂.unique (hgate_lt b₂ (not_le.mp hb₂)), dist_self] at hgt
      exact False.elim (lt_irrefl 0 hgt)
  have hInter : (⋂ n, A n) = {q : ℚ | 2 < (q : ℝ) ^ 2 ∧ 0 < q} := by
    ext q; simp only [mem_iInter, mem_Ici, mem_ofPred_eq, A]
    refine ⟨fun hq ↦ ?_, fun ⟨hq2, hq0⟩ n ↦ ?_⟩
    · have hge : Real.sqrt 2 ≤ (q : ℝ) := by
        by_contra hlt; push Not at hlt
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hlt) (by norm_num : (1 / 2 : ℝ) < 1)
        have h1 : (s n : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq n
        rw [one_div_pow] at hn; linarith [hlt_s_add n]
      have hgt : Real.sqrt 2 < (q : ℝ) :=
        lt_of_le_of_ne hge fun heq ↦ irrational_sqrt_two ⟨q, heq.symm⟩
      have hq0_real : (0 : ℝ) < (q : ℝ) := (Real.sqrt_pos.mpr (by norm_num)).trans hgt
      refine ⟨?_, by exact_mod_cast hq0_real⟩
      have hsq : Real.sqrt 2 ^ 2 < (q : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
      rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    · have hq0_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
      have hgt : Real.sqrt 2 < (q : ℝ) := by rw [Real.sqrt_lt' hq0_real]; exact hq2
      exact_mod_cast ((hs_lt n).trans hgt).le
  refine ⟨A, fun _ _ hmn ↦ Ici_subset_Ici.mpr (hs_mono hmn), fun n ↦ hIci_dc (s n),
    hInter, hInter ▸ ⟨2, by norm_num, by norm_num⟩, ?_⟩
  rw [hInter]; intro hG; obtain ⟨g, hg⟩ := hG.2 (0 : ℚ)
  have hg0 : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg.mem.2
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn ((Real.sqrt_lt' hg0).mpr hg.mem.1)
  have hq0 : (0 : ℝ) < (q : ℝ) := (Real.sqrt_pos.mpr (by norm_num)).trans hq_gt
  have hq_mem : q ∈ {q : ℚ | 2 < (q : ℝ) ^ 2 ∧ 0 < q} := by
    refine ⟨?_, by exact_mod_cast hq0⟩
    have hsq : Real.sqrt 2 ^ 2 < (q : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  have hle := hg.dist_le hq_mem
  simp only [Rat.dist_eq, Rat.cast_zero, zero_sub, abs_neg, abs_of_pos hg0, abs_of_pos hq0] at hle
  linarith

end Witnesses

end Papers.arxiv_2502_14813
