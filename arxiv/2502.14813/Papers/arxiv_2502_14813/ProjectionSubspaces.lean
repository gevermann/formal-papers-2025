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

public import PaperLib.Analysis.GromovHyperbolicDomains.GromovHyperbolic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2502_14813.DeltaClosed

/-!
# Projection Subspaces, Gate-Set Geometry, and Distance Separation

Formalizes the first part of Section 4 (*Projection subspaces of $\mathbb{H}_{\mathcal{C}}$*) of
Katrin Tent, *On universal-homogeneous hyperbolic graphs and spaces and their isometry groups*
(`arXiv:2502.14813`), covering gate images, infimal set distance, projection distance, mutual gate
isometry, $\delta$-closedness of gate images, and sharp distance-separation thresholds between
$\delta$-closed subsets:

1. **Gate images and projection distance**: `gateImage`, `setDist`, `projDist`, attainment of
   `Metric.infDist` and `setDist` by gate pairs, diameter bounds $\mathrm{diam}(G_A(B)) \le \delta$
   and $\mathrm{diam}(G_B(A)) \le \delta$ for disjoint $\delta$-closed subsets, and the canonical
   mutual gate isometry $G_A(B) \simeq_i G_B(A)$ (`gateImageIsometryEquiv`,
   `gateImage_diam_and_isometry`).
2. **$\delta$-closedness of gate images**: for disjoint
   $\delta$-closed subsets $A, B$, both $G_A(B)$ and $G_B(A)$ are always $\delta$-closed in $X$ and
   in $A, B$ (`gateImage_isDeltaClosed`), while the 5-point configuration in the source remark fails
   to make $B = \{y_0, y_2\}$ gated (`remark_gateSet_example_not_gated`,
   `remark_gateSet_example_not_both_gated`).
3. **Distance separation**: 6-point and 9-point Gromov
   $\delta$-hyperbolic counterexamples at threshold $\delta$ for every $\delta > 0$
   (`counterexample_closedSetsBetween_sixPt`, `counterexample_closedSetsBetween_below_sum`,
   `counterexample_closedSetsBetween_below_left`), together with the sharp repaired separation
   theorem at threshold $2\delta$ (`closedSetsBetween_two_mul_delta`), its boundary sharpness
   witness (`sharpness_closedSetsBetween_at_two_mul_delta`), and the $3\delta$ separation theorem
   (`closedSetsBetween_three_mul_delta`).

## Main declarations

- `gateImage`, `setDist`, `projDist`, `dist_gate_eq_infDist`, `gateImage_dist_eq_infDist`,
  `dist_gate_eq_setDist`, `gateImageIsometryEquiv`, `isGated_gateImage`, `gateImage_diam_le`,
  `gateImage_diam_and_isometry`
- `gateImage_isDeltaClosed`, `remark_gateSet_example_not_gated`,
  `remark_gateSet_example_not_both_gated`
- `closedSetsBetween_two_mul_delta`, `closedSetsBetween_three_mul_delta`,
  `counterexample_closedSetsBetween_sixPt`, `counterexample_closedSetsBetween_below_sum`,
  `counterexample_closedSetsBetween_below_left`, `sharpness_closedSetsBetween_at_two_mul_delta`
- `isDeltaHyperbolic_prod_of_zero_of_dist_le`, `isDeltaClosed_of_isGated_of_diam_le`,
  `isDeltaClosed_triple_of_gates`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  `\label{lem: projections}`,
  `\label{lem:closed sets between}`.

## Formalization Notes

- `\label{rem:gate set not closed}` (`hyperbolicUrysohn.tex:550-552`): gate images of disjoint
  $\delta$-closed subsets are always $\delta$-closed (`gateImage_isDeltaClosed`), and the 5-point
  example in the remark cannot have both $A$ and $B$ gated
  (`remark_gateSet_example_not_both_gated`).
- `\label{lem:closed sets between}` (`hyperbolicUrysohn.tex:561-567`): separation from
  $d_Y^\pi(X, Z) > \delta$ does not hold in $\delta$-hyperbolic spaces for $\delta > 0$; the sharp
  threshold for $d(X, Z) > d(X, Y) + d(Y, Z)$ is $2\delta$ (`closedSetsBetween_two_mul_delta`) and
  $d(X, Z) > d(X, Y) + d(Y, Z) + \delta$ holds above $3\delta$
  (`closedSetsBetween_three_mul_delta`). See `README.md#formalization-notes`.
-/

@[expose] public section

open Metric Set

namespace Papers.arxiv_2502_14813

/-! ### Gate Images, Infimal Set Distance, and Projection Distance -/

section PseudoMetricDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- The *gate image* $G_A(B) = \{g_A(b) \mid b \in B\}$ of $B \subseteq X$ onto a gated subset
$A \subseteq X$ under `Metric.gate A hA`. -/
noncomputable def gateImage (A : Set X) (hA : IsGated A) (B : Set X) : Set X := gate A hA '' B
lemma gateImage_def (A : Set X) (hA : IsGated A) (B : Set X) :
    gateImage A hA B = gate A hA '' B := rfl
@[simp, grind =] lemma mem_gateImage_iff {A B : Set X} {hA : IsGated A} {a : X} :
    a ∈ gateImage A hA B ↔ ∃ b ∈ B, gate A hA b = a := Iff.rfl
lemma gateImage_subset (A : Set X) (hA : IsGated A) (B : Set X) : gateImage A hA B ⊆ A := by
  rintro _ ⟨b, _, rfl⟩; exact gate_mem A hA b
lemma gateImage_nonempty (A : Set X) (hA : IsGated A) {B : Set X} (hB : B.Nonempty) :
    (gateImage A hA B).Nonempty := hB.image (gate A hA)
lemma gateImage_mono (A : Set X) (hA : IsGated A) {B₁ B₂ : Set X} (h : B₁ ⊆ B₂) :
    gateImage A hA B₁ ⊆ gateImage A hA B₂ := image_mono h
lemma gateImage_union (A : Set X) (hA : IsGated A) (B₁ B₂ : Set X) :
    gateImage A hA (B₁ ∪ B₂) = gateImage A hA B₁ ∪ gateImage A hA B₂ := image_union _ _ _
lemma gate_mem_gateImage (A : Set X) (hA : IsGated A) {B : Set X} {b : X} (hb : b ∈ B) :
    gate A hA b ∈ gateImage A hA B := ⟨b, hb, rfl⟩

/-- Every gate in a gated subset $A \subseteq X$ attains `Metric.infDist`:
$d(b, g_A(b)) = \mathrm{infDist}(b, A)$. -/
theorem dist_gate_eq_infDist (A : Set X) (hA : IsGated A) (b : X) :
    dist b (gate A hA b) = Metric.infDist b A :=
  le_antisymm ((Metric.le_infDist hA.nonempty).mpr fun _ ha ↦ dist_gate_le A hA b ha)
    (Metric.infDist_le_dist_of_mem (gate_mem A hA b))

/-- The infimal distance $d(A, B) = \inf \{d(a, b) \mid a \in A,\; b \in B\}$ between two subsets
of a pseudometric space. -/
noncomputable def setDist (A B : Set X) : ℝ := sInf {r : ℝ | ∃ a ∈ A, ∃ b ∈ B, r = dist a b}
lemma setDist_def (A B : Set X) :
    setDist A B = sInf {r : ℝ | ∃ a ∈ A, ∃ b ∈ B, r = dist a b} := rfl
lemma setDist_nonneg (A B : Set X) : 0 ≤ setDist A B :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ dist_nonneg

lemma setDist_comm (A B : Set X) : setDist A B = setDist B A := by
  rw [setDist_def, setDist_def]; congr 1; ext r; simp only [mem_ofPred_eq]
  exact ⟨fun ⟨a, ha, b, hb, hr⟩ ↦ ⟨b, hb, a, ha, by rwa [dist_comm]⟩,
    fun ⟨b, hb, a, ha, hr⟩ ↦ ⟨a, ha, b, hb, by rwa [dist_comm]⟩⟩

lemma setDist_le_dist {A B : Set X} {a b : X} (ha : a ∈ A) (hb : b ∈ B) :
    setDist A B ≤ dist a b :=
  csInf_le ⟨0, fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ dist_nonneg⟩ ⟨a, ha, b, hb, rfl⟩

lemma le_setDist {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) {c : ℝ}
    (hc : ∀ a ∈ A, ∀ b ∈ B, c ≤ dist a b) : c ≤ setDist A B :=
  le_csInf ⟨dist hA.some hB.some, hA.some, hA.some_mem, hB.some, hB.some_mem, rfl⟩
    fun _ ⟨a, ha, b, hb, hr⟩ ↦ hr ▸ hc a ha b hb

lemma setDist_eq_of_mem_le {A B : Set X} {a₀ b₀ : X} {c : ℝ}
    (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) (heq : dist a₀ b₀ = c)
    (hle : ∀ a ∈ A, ∀ b ∈ B, c ≤ dist a b) : setDist A B = c :=
  le_antisymm (heq ▸ setDist_le_dist ha₀ hb₀) (le_setDist ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩ hle)

/-- The projection distance $d_Y^\pi(A, B) = \mathrm{diam}(G_Y(A) \cup G_Y(B))$ between subsets
$A, B \subseteq X$ measured in a gated subset $Y$. -/
noncomputable def projDist (Y : Set X) (hY : IsGated Y) (A B : Set X) : ℝ :=
  Metric.diam (gateImage Y hY A ∪ gateImage Y hY B)
lemma projDist_def (Y : Set X) (hY : IsGated Y) (A B : Set X) :
    projDist Y hY A B = Metric.diam (gateImage Y hY A ∪ gateImage Y hY B) := rfl
lemma projDist_comm (Y : Set X) (hY : IsGated Y) (A B : Set X) :
    projDist Y hY A B = projDist Y hY B A := by rw [projDist_def, projDist_def, union_comm]
lemma projDist_nonneg (Y : Set X) (hY : IsGated Y) (A B : Set X) : 0 ≤ projDist Y hY A B :=
  Metric.diam_nonneg
@[simp] lemma projDist_self (Y : Set X) (hY : IsGated Y) (A : Set X) :
    projDist Y hY A A = Metric.diam (gateImage Y hY A) := by rw [projDist_def, union_self]

/-- Equality criterion for `projDist` from an attaining pair in $G_Y(A) \cup G_Y(B)$ and a
pointwise upper bound. -/
lemma projDist_eq_of_mem_le {Y A B : Set X} (hY : IsGated Y) {u v : X} {c : ℝ}
    (hu : u ∈ gateImage Y hY A ∪ gateImage Y hY B)
    (hv : v ∈ gateImage Y hY A ∪ gateImage Y hY B) (huv : dist u v = c)
    (hle : ∀ p ∈ gateImage Y hY A ∪ gateImage Y hY B,
      ∀ q ∈ gateImage Y hY A ∪ gateImage Y hY B, dist p q ≤ c) :
    projDist Y hY A B = c := by
  rw [projDist_def]
  have hbdd : Bornology.IsBounded (gateImage Y hY A ∪ gateImage Y hY B) :=
    Metric.isBounded_iff.mpr ⟨c, hle⟩
  exact le_antisymm
    (Metric.diam_le_of_forall_dist_le_of_nonempty ⟨u, hu⟩ hle)
    (huv ▸ Metric.dist_le_diam_of_mem hbdd hu hv)

/-- Triangle inequality for `projDist` whenever $C$ is nonempty and all three gate images onto $Y$
are bounded. -/
theorem projDist_le_add (Y : Set X) (hY : IsGated Y) {A B C : Set X} (hC : C.Nonempty)
    (hbA : Bornology.IsBounded (gateImage Y hY A))
    (hbB : Bornology.IsBounded (gateImage Y hY B))
    (hbC : Bornology.IsBounded (gateImage Y hY C)) :
    projDist Y hY A B ≤ projDist Y hY A C + projDist Y hY C B := by
  obtain ⟨p, hp⟩ := gateImage_nonempty Y hY hC
  rw [projDist_def, projDist_def, projDist_def]
  refine Metric.diam_le_of_forall_dist_le
    (add_nonneg Metric.diam_nonneg Metric.diam_nonneg) fun u hu v hv ↦ ?_
  have hAC : Bornology.IsBounded (gateImage Y hY A ∪ gateImage Y hY C) := hbA.union hbC
  have hCB : Bornology.IsBounded (gateImage Y hY C ∪ gateImage Y hY B) := hbC.union hbB
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · have huv := Metric.dist_le_diam_of_mem hAC (Or.inl hu) (Or.inl hv)
    linarith [Metric.diam_nonneg (s := gateImage Y hY C ∪ gateImage Y hY B)]
  · have hup := Metric.dist_le_diam_of_mem hAC (Or.inl hu) (Or.inr hp)
    have hpv := Metric.dist_le_diam_of_mem hCB (Or.inl hp) (Or.inr hv)
    linarith [dist_triangle u p v]
  · have hup := Metric.dist_le_diam_of_mem hCB (Or.inr hu) (Or.inl hp)
    have hpv := Metric.dist_le_diam_of_mem hAC (Or.inr hp) (Or.inl hv)
    linarith [dist_triangle u p v]
  · have huv := Metric.dist_le_diam_of_mem hCB (Or.inr hu) (Or.inr hv)
    linarith [Metric.diam_nonneg (s := gateImage Y hY A ∪ gateImage Y hY C)]

end PseudoMetricDefs

/-! ### Parallelism, Mutual Isometry, and Diameter Bounds -/

section GateImages

variable {X : Type*} [MetricSpace X]

lemma gateImage_of_subset {A B : Set X} (hA : IsGated A) (hBA : B ⊆ A) :
    gateImage A hA B = B := by
  ext x; simp only [mem_gateImage_iff]
  exact ⟨fun ⟨b, hb, h⟩ ↦ ((gate_of_mem hA (hBA hb)).symm.trans h) ▸ hb,
    fun hx ↦ ⟨x, hx, gate_of_mem hA (hBA hx)⟩⟩

/-- Dress--Scharlau involution on gate images: for gated subsets $A, B \subseteq X$ and any
$a \in G_A(B)$, we have $g_A(g_B(a)) = a$. -/
theorem gate_gate_of_mem_gateImage {A B : Set X} (hA : IsGated A) (hB : IsGated B)
    {a : X} (ha : a ∈ gateImage A hA B) : gate A hA (gate B hB a) = a := by
  obtain ⟨b, hb, rfl⟩ := ha
  let a₁ := gate A hA b
  let b₁ := gate B hB a₁
  let a₂ := gate A hA b₁
  have h1 := dist_eq_dist_gate_add A hA b (gate_mem A hA b₁)
  have h2 := dist_eq_dist_gate_add B hB a₁ hb
  have h3 := dist_eq_dist_gate_add A hA b₁ (gate_mem A hA b)
  have htri := dist_triangle b b₁ a₂
  rw [dist_comm a₁ b, dist_comm a₁ b₁, dist_comm b₁ b] at h2
  rw [dist_comm a₂ a₁] at h3
  exact (eq_of_dist_eq_zero (by linarith [dist_nonneg (x := a₁) (y := a₂)])).symm

/-- The gate image $G_A(B)$ coincides with the gate image $G_A(G_B(A))$. -/
theorem gateImage_eq_gateImage_gateImage {A B : Set X} (hA : IsGated A) (hB : IsGated B) :
    gateImage A hA B = gate A hA '' gateImage B hB A := by
  refine Subset.antisymm (fun a ha ↦ ?_) (image_mono (gateImage_subset B hB A))
  exact ⟨gate B hB a, gate_mem_gateImage B hB (gateImage_subset A hA B ha),
    gate_gate_of_mem_gateImage hA hB ha⟩

/-- The gate map $g_B$ preserves distances on $G_A(B)$. -/
lemma dist_gate_gate_eq_of_mem_gateImage {A B : Set X} (hA : IsGated A) (hB : IsGated B)
    {a₁ a₂ : X} (ha₁ : a₁ ∈ gateImage A hA B) (ha₂ : a₂ ∈ gateImage A hA B) :
    dist (gate B hB a₁) (gate B hB a₂) = dist a₁ a₂ := by
  refine le_antisymm (dist_gate_gate_le B hB a₁ a₂) ?_
  have h := dist_gate_gate_le A hA (gate B hB a₁) (gate B hB a₂)
  rwa [gate_gate_of_mem_gateImage hA hB ha₁, gate_gate_of_mem_gateImage hA hB ha₂] at h

private lemma dist_gate_eq_dist_gate_of_mem_gateImage {A B : Set X} (hA : IsGated A)
    (hB : IsGated B) {a₁ a₂ : X} (ha₁ : a₁ ∈ gateImage A hA B) (ha₂ : a₂ ∈ gateImage A hA B) :
    dist a₁ (gate B hB a₁) = dist a₂ (gate B hB a₂) := by
  have h1 := dist_eq_dist_gate_add B hB a₁ (gate_mem B hB a₂)
  have h2 := dist_eq_dist_gate_add A hA (gate B hB a₂) (gateImage_subset A hA B ha₁)
  rw [gate_gate_of_mem_gateImage hA hB ha₂] at h2
  have hiso := dist_gate_gate_eq_of_mem_gateImage hA hB ha₁ ha₂
  rw [dist_comm (gate B hB a₂) a₁, dist_comm (gate B hB a₂) a₂, dist_comm a₂ a₁] at h2
  linarith

/-- Every point $a \in G_A(B)$ realizes the infimal set distance: $d(a, g_B(a)) = d(A, B)$. -/
theorem dist_gate_eq_setDist {A B : Set X} (hA : IsGated A) (hB : IsGated B)
    {a : X} (ha : a ∈ gateImage A hA B) : dist a (gate B hB a) = setDist A B := by
  refine le_antisymm ?_ (setDist_le_dist (gateImage_subset A hA B ha) (gate_mem B hB a))
  refine le_setDist hA.nonempty hB.nonempty fun x hx y hy ↦ ?_
  let a' := gate A hA y
  have ha' : a' ∈ gateImage A hA B := gate_mem_gateImage A hA hy
  have hpar := dist_gate_eq_dist_gate_of_mem_gateImage hA hB ha ha'
  have h1 := dist_gate_le A hA y hx
  have h2 := dist_gate_le B hB a' hy
  rw [dist_comm y x, dist_comm y a'] at h1
  linarith

/-- Every point $a \in G_A(B)$ simultaneously realizes `Metric.infDist a B` and `setDist A B`. -/
theorem gateImage_dist_eq_infDist {A B : Set X} (hA : IsGated A) (hB : IsGated B)
    {a : X} (ha : a ∈ gateImage A hA B) :
    dist a (gate B hB a) = Metric.infDist a B ∧ Metric.infDist a B = setDist A B :=
  ⟨dist_gate_eq_infDist B hB a,
    (dist_gate_eq_infDist B hB a).symm.trans (dist_gate_eq_setDist hA hB ha)⟩

/-- Disjoint gated subsets of a metric space lie at strictly positive set distance. -/
theorem setDist_pos_of_disjoint {A B : Set X} (hA : IsGated A) (hB : IsGated B)
    (hdisj : Disjoint A B) : 0 < setDist A B := by
  obtain ⟨a, ha⟩ := gateImage_nonempty A hA hB.nonempty
  rw [← dist_gate_eq_setDist hA hB ha]
  refine dist_pos.mpr fun heq ↦ Set.disjoint_left.mp hdisj (gateImage_subset A hA B ha) ?_
  exact heq ▸ gate_mem B hB a

/-- Canonical isometric equivalence $G_A(B) \simeq_i G_B(A)$ given by the mutual gate projections
$g_B$ and $g_A$. -/
noncomputable def gateImageIsometryEquiv {A B : Set X} (hA : IsGated A) (hB : IsGated B) :
    gateImage A hA B ≃ᵢ gateImage B hB A where
  toFun a := ⟨gate B hB a.1, gate_mem_gateImage B hB (gateImage_subset A hA B a.2)⟩
  invFun b := ⟨gate A hA b.1, gate_mem_gateImage A hA (gateImage_subset B hB A b.2)⟩
  left_inv a := Subtype.ext (gate_gate_of_mem_gateImage hA hB a.2)
  right_inv b := Subtype.ext (gate_gate_of_mem_gateImage hB hA b.2)
  isometry_toFun := Isometry.of_dist_eq fun a₁ a₂ ↦
    dist_gate_gate_eq_of_mem_gateImage hA hB a₁.2 a₂.2

@[simp] lemma gateImageIsometryEquiv_apply {A B : Set X} (hA : IsGated A) (hB : IsGated B)
    (a : gateImage A hA B) : (gateImageIsometryEquiv hA hB a).1 = gate B hB a.1 := rfl

@[simp] lemma gateImageIsometryEquiv_symm_apply {A B : Set X} (hA : IsGated A) (hB : IsGated B)
    (b : gateImage B hB A) : ((gateImageIsometryEquiv hA hB).symm b).1 = gate A hA b.1 := rfl

/-- The gate image of a gated subset onto another gated subset is gated (Dress--Scharlau). -/
theorem isGated_gateImage {A B : Set X} (hA : IsGated A) (hB : IsGated B) :
    IsGated (gateImage A hA B) := by
  refine ⟨gateImage_nonempty A hA hB.nonempty, fun x ↦ ?_⟩
  let a := gate A hA x
  let b := gate B hB a
  let p := gate A hA b
  have hb_im : b ∈ gateImage B hB A := gate_mem_gateImage B hB (gate_mem A hA x)
  have hp_im : p ∈ gateImage A hA B := gate_mem_gateImage A hA (gate_mem B hB a)
  have hgp : gate B hB p = b := gate_gate_of_mem_gateImage hB hA hb_im
  refine ⟨p, hp_im, fun q hq ↦ ?_⟩
  let r := gate B hB q
  have hqr : gate A hA r = q := gate_gate_of_mem_gateImage hA hB hq
  have h1 := dist_eq_dist_gate_add B hB a (gate_mem B hB q)
  have h2 := dist_eq_dist_gate_add A hA b (gate_mem A hA x)
  have h3 := dist_eq_dist_gate_add A hA r (gate_mem A hA x)
  rw [hqr] at h3
  have hpb : dist p b = setDist A B := by rw [← hgp]; exact dist_gate_eq_setDist hA hB hp_im
  have hq_r : dist q r = setDist A B := dist_gate_eq_setDist hA hB hq
  have hbr : dist b r = dist p q := by
    rw [← hgp]; exact dist_gate_gate_eq_of_mem_gateImage hA hB hp_im hq
  rw [dist_comm b a, dist_comm b p, dist_comm p a] at h2
  rw [dist_comm r a, dist_comm r q, dist_comm q a] at h3
  have haq : dist a q = dist a p + dist p q := by linarith
  have hxq := dist_eq_dist_gate_add A hA x (gateImage_subset A hA B hq)
  have hxp := dist_eq_dist_gate_add A hA x (gateImage_subset A hA B hp_im)
  linarith

/-- For disjoint $\delta$-closed subsets $A, B \subseteq X$, any two points of $G_A(B)$ lie at
distance at most $\delta$. -/
theorem dist_le_delta_of_mem_gateImage {δ : ℝ} {A B : Set X}
    (hA : IsDeltaClosed δ A) (hB : IsDeltaClosed δ B) (hdisj : Disjoint A B)
    {a₁ a₂ : X} (ha₁ : a₁ ∈ gateImage A hA.isGated B) (ha₂ : a₂ ∈ gateImage A hA.isGated B) :
    dist a₁ a₂ ≤ δ := by
  by_contra hgt
  obtain ⟨b₁, hb₁, rfl⟩ := ha₁
  obtain ⟨b₂, hb₂, rfl⟩ := ha₂
  have heq := hA.dist_eq_of_gt_delta (b₁ := b₁) (b₂ := b₂) (not_le.mp hgt)
  have ht1 := dist_triangle (gate A hA.isGated b₁) (gate A hA.isGated b₂) b₂
  have ht2 := dist_triangle b₁ (gate A hA.isGated b₁) b₂
  have hgeo : IsGeodeticTriple b₁ (gate A hA.isGated b₁) b₂ := by
    rw [isGeodeticTriple_iff]; linarith
  exact Set.disjoint_left.mp hdisj (gate_mem A hA.isGated b₁)
    (isMetricConvex_iff.mp hB.isMetricConvex hb₁ hb₂ hgeo)

/-- Two disjoint $\delta$-closed subsets force $\delta \ge 0$. -/
lemma IsDeltaClosed.nonneg_of_disjoint {δ : ℝ} {A B : Set X}
    (hA : IsDeltaClosed δ A) (hB : IsDeltaClosed δ B) (hdisj : Disjoint A B) : 0 ≤ δ := by
  obtain ⟨a, ha⟩ := gateImage_nonempty A hA.isGated hB.nonempty
  have h := dist_le_delta_of_mem_gateImage hA hB hdisj ha ha
  rwa [dist_self] at h

/-- For disjoint $\delta$-closed subsets $A, B \subseteq X$, $G_A(B)$ is bounded. -/
theorem isBounded_gateImage {δ : ℝ} {A B : Set X}
    (hA : IsDeltaClosed δ A) (hB : IsDeltaClosed δ B) (hdisj : Disjoint A B) :
    Bornology.IsBounded (gateImage A hA.isGated B) :=
  Metric.isBounded_iff.mpr ⟨δ, fun _ hx _ hy ↦ dist_le_delta_of_mem_gateImage hA hB hdisj hx hy⟩

/-- For disjoint $\delta$-closed subsets $A, B \subseteq X$, $\mathrm{diam}(G_A(B)) \le \delta$. -/
theorem gateImage_diam_le {δ : ℝ} {A B : Set X}
    (hA : IsDeltaClosed δ A) (hB : IsDeltaClosed δ B) (hdisj : Disjoint A B) :
    Metric.diam (gateImage A hA.isGated B) ≤ δ :=
  Metric.diam_le_of_forall_dist_le_of_nonempty (gateImage_nonempty A hA.isGated hB.nonempty)
    fun _ hx _ hy ↦ dist_le_delta_of_mem_gateImage hA hB hdisj hx hy

/-- Full statement of `\label{lem: projections}`: for disjoint $\delta$-closed subsets $A, B$ of a
metric space $X$, both gate images $G_A(B)$ and $G_B(A)$ have diameter at most $\delta$, every
point of either gate image attains `Metric.infDist` and `setDist A B` via its opposite gate, and
the mutual gate projections induce an isometric equivalence $G_A(B) \simeq_i G_B(A)$. -/
theorem gateImage_diam_and_isometry {δ : ℝ} {A B : Set X}
    (hA : IsDeltaClosed δ A) (hB : IsDeltaClosed δ B) (hdisj : Disjoint A B) :
    Metric.diam (gateImage A hA.isGated B) ≤ δ ∧
    Metric.diam (gateImage B hB.isGated A) ≤ δ ∧
    (∀ a ∈ gateImage A hA.isGated B,
      dist a (gate B hB.isGated a) = Metric.infDist a B ∧
        dist a (gate B hB.isGated a) = setDist A B) ∧
    (∀ b ∈ gateImage B hB.isGated A,
      dist b (gate A hA.isGated b) = Metric.infDist b A ∧
        dist b (gate A hA.isGated b) = setDist A B) ∧
    (∃ e : gateImage A hA.isGated B ≃ᵢ gateImage B hB.isGated A,
      (∀ a : gateImage A hA.isGated B, (e a).1 = gate B hB.isGated a.1) ∧
      (∀ b : gateImage B hB.isGated A, (e.symm b).1 = gate A hA.isGated b.1)) :=
  ⟨gateImage_diam_le hA hB hdisj,
    gateImage_diam_le hB hA hdisj.symm,
    fun _ ha ↦ ⟨dist_gate_eq_infDist B hB.isGated _, dist_gate_eq_setDist hA.isGated hB.isGated ha⟩,
    fun _ hb ↦ ⟨dist_gate_eq_infDist A hA.isGated _,
      (dist_gate_eq_setDist hB.isGated hA.isGated hb).trans (setDist_comm B A)⟩,
    ⟨gateImageIsometryEquiv hA.isGated hB.isGated, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

end GateImages

/-! ### $\delta$-Closedness of Gate Images -/

section GateSetClosedRemark

/-- Whenever $A$ and $B$ are disjoint $\delta$-closed subsets of a metric space $X$, both gate
images $G_A(B)$ and $G_B(A)$ are always $\delta$-closed in $X$ and in the subspaces $A$ and $B$. -/
theorem gateImage_isDeltaClosed {X : Type*} [MetricSpace X] {δ : ℝ} {A B : Set X}
    (hA : IsDeltaClosed δ A) (hB : IsDeltaClosed δ B) (hdisj : Disjoint A B) :
    IsDeltaClosed δ (gateImage A hA.isGated B) ∧
    IsDeltaClosed δ ((Subtype.val : A → X) ⁻¹' gateImage A hA.isGated B) ∧
    IsDeltaClosed δ (gateImage B hB.isGated A) ∧
    IsDeltaClosed δ ((Subtype.val : B → X) ⁻¹' gateImage B hB.isGated A) := by
  have hdcA : IsDeltaClosed δ (gateImage A hA.isGated B) :=
    isDeltaClosed_iff.mpr ⟨isGated_gateImage hA.isGated hB.isGated, fun _ _ g₁ g₂ _ _ hg₁ hg₂ hgt ↦
      False.elim (hgt.not_ge (dist_le_delta_of_mem_gateImage hA hB hdisj hg₁.mem hg₂.mem))⟩
  have hdcB : IsDeltaClosed δ (gateImage B hB.isGated A) :=
    isDeltaClosed_iff.mpr ⟨isGated_gateImage hB.isGated hA.isGated, fun _ _ g₁ g₂ _ _ hg₁ hg₂ hgt ↦
      False.elim (hgt.not_ge (dist_le_delta_of_mem_gateImage hB hA hdisj.symm hg₁.mem hg₂.mem))⟩
  exact ⟨hdcA, hdcA.of_subset (gateImage_subset A hA.isGated B),
    hdcB, hdcB.of_subset (gateImage_subset B hB.isGated A)⟩

private lemma no_gate_pair_of_dists {X : Type*} [MetricSpace X] {x y₀ y₂ : X}
    (h1 : dist x y₂ ≠ dist x y₀ + dist y₀ y₂) (h2 : dist x y₀ ≠ dist x y₂ + dist y₀ y₂) :
    ¬ ∃ g : X, IsGate ({y₀, y₂} : Set X) x g := by
  rintro ⟨g, hg⟩
  rcases (by simpa using hg.mem : g = y₀ ∨ g = y₂) with rfl | rfl
  · exact h1 (hg.dist_eq (show y₂ ∈ ({g, y₂} : Set X) by simp))
  · have h := hg.dist_eq (show y₀ ∈ ({y₀, g} : Set X) by simp)
    rw [dist_comm g y₀] at h
    exact h2 h

/-- In any metric space containing points $x_0, x_1, x_2, y_0, y_2$ with
$d(x_0, y_0) = d(x_2, y_2) = d(y_0, y_2) = \delta > 0$, $d(x_1, x_0) = \delta / 3$, and
$d(x_1, x_2) = 2\delta / 3$, if $A = \{x_0, x_1, x_2\}$ has gate $x_0$ for $y_0$ and gate $x_2$
for $y_2$, then $B = \{y_0, y_2\}$ admits no gate for $x_1$. -/
theorem remark_gateSet_example_not_gated {X : Type*} [MetricSpace X] {δ : ℝ} (hδ : 0 < δ)
    {x₀ x₁ x₂ y₀ y₂ : X}
    (hx₀y₀ : dist x₀ y₀ = δ) (hx₂y₂ : dist x₂ y₂ = δ) (hy₀y₂ : dist y₀ y₂ = δ)
    (hx₁x₀ : dist x₁ x₀ = δ / 3) (hx₁x₂ : dist x₁ x₂ = 2 * δ / 3)
    (hy₀ : IsGate ({x₀, x₁, x₂} : Set X) y₀ x₀)
    (hy₂ : IsGate ({x₀, x₁, x₂} : Set X) y₂ x₂) :
    ¬ ∃ g : X, IsGate ({y₀, y₂} : Set X) x₁ g := by
  have hx₁y₀ : dist x₁ y₀ = 4 * δ / 3 := by
    have h := hy₀.dist_eq (show x₁ ∈ ({x₀, x₁, x₂} : Set X) by simp)
    rw [dist_comm y₀ x₁, dist_comm y₀ x₀, dist_comm x₀ x₁, hx₀y₀, hx₁x₀] at h; linarith
  have hx₁y₂ : dist x₁ y₂ = 5 * δ / 3 := by
    have h := hy₂.dist_eq (show x₁ ∈ ({x₀, x₁, x₂} : Set X) by simp)
    rw [dist_comm y₂ x₁, dist_comm y₂ x₂, dist_comm x₂ x₁, hx₂y₂, hx₁x₂] at h; linarith
  exact no_gate_pair_of_dists (by linarith) (by linarith)

/-- For any $\delta > 0$ and disjoint sets $A = \{x_0, x_1, x_2\}$ and $B = \{y_0, y_2\}$ in any
metric space satisfying $d(x_0, y_0) = d(x_2, y_2) = d(x_0, x_2) = d(y_0, y_2) = \delta$,
$d(x_1, x_0) = \delta / 3$, and $d(x_1, x_2) = 2\delta / 3$, $A$ and $B$ cannot both be gated
inside $A \cup B$. -/
theorem remark_gateSet_example_not_both_gated {X : Type*} [MetricSpace X] {δ : ℝ} (hδ : 0 < δ)
    {x₀ x₁ x₂ y₀ y₂ : X}
    (hx₀y₀ : dist x₀ y₀ = δ) (hx₂y₂ : dist x₂ y₂ = δ)
    (hx₀x₂ : dist x₀ x₂ = δ) (hy₀y₂ : dist y₀ y₂ = δ)
    (hx₁x₀ : dist x₁ x₀ = δ / 3) (hx₁x₂ : dist x₁ x₂ = 2 * δ / 3)
    (hdisj : Disjoint ({x₀, x₁, x₂} : Set X) ({y₀, y₂} : Set X)) :
    ¬ (IsGated ((Subtype.val : (({x₀, x₁, x₂} : Set X) ∪ {y₀, y₂} : Set X) → X) ⁻¹'
        {x₀, x₁, x₂}) ∧
      IsGated ((Subtype.val : (({x₀, x₁, x₂} : Set X) ∪ {y₀, y₂} : Set X) → X) ⁻¹'
        {y₀, y₂})) := by
  let A : Set X := {x₀, x₁, x₂}
  let B : Set X := {y₀, y₂}
  rw [isGated_subtype_iff subset_union_left, isGated_subtype_iff subset_union_right]
  rintro ⟨⟨_, hAg⟩, ⟨_, hBg⟩⟩
  have hmemA₀ : x₀ ∈ A := by simp [A]
  have hmemA₁ : x₁ ∈ A := by simp [A]
  have hmemA₂ : x₂ ∈ A := by simp [A]
  have hmemB₀ : y₀ ∈ B := by simp [B]
  have hmemB₂ : y₂ ∈ B := by simp [B]
  obtain ⟨g₀, hg₀⟩ := hAg y₀ (Or.inr hmemB₀)
  obtain ⟨g₂, hg₂⟩ := hAg y₂ (Or.inr hmemB₂)
  have hg₀_cases : g₀ = x₀ ∨ g₀ = x₁ ∨ g₀ = x₂ := by simpa [A] using hg₀.mem
  have hg₂_cases : g₂ = x₀ ∨ g₂ = x₁ ∨ g₂ = x₂ := by simpa [A] using hg₂.mem
  have hx₀y₂_fail (hg₂' : IsGate A y₂ x₁) : False := by
    have h21 : dist y₂ x₁ = δ / 3 := by
      have h := hg₂'.dist_eq hmemA₂; rw [dist_comm y₂ x₂, hx₂y₂, hx₁x₂] at h; linarith
    have h02 : dist x₀ y₂ = 2 * δ / 3 := by
      have h := hg₂'.dist_eq hmemA₀; rw [dist_comm y₂ x₀, hx₁x₀] at h; linarith
    exact no_gate_pair_of_dists (by linarith) (by linarith) (hBg x₀ (Or.inl hmemA₀))
  rcases hg₀_cases with h₀ | h₀ | h₀
  · rw [h₀] at hg₀
    rcases hg₂_cases with h₂ | h₂ | h₂
    · rw [h₂] at hg₂
      have h := hg₂.dist_eq hmemA₂; rw [dist_comm y₂ x₂, hx₂y₂, hx₀x₂] at h
      exact Set.disjoint_left.mp hdisj hmemA₀ (eq_of_dist_eq_zero (by linarith) ▸ hmemB₂)
    · rw [h₂] at hg₂; exact hx₀y₂_fail hg₂
    · rw [h₂] at hg₂
      exact remark_gateSet_example_not_gated hδ hx₀y₀ hx₂y₂ hy₀y₂ hx₁x₀ hx₁x₂ hg₀ hg₂
        (hBg x₁ (Or.inl hmemA₁))
  · rw [h₀] at hg₀
    rcases hg₂_cases with h₂ | h₂ | h₂
    · rw [h₂] at hg₂
      have h := hg₂.dist_eq hmemA₂; rw [dist_comm y₂ x₂, hx₂y₂, hx₀x₂] at h
      exact Set.disjoint_left.mp hdisj hmemA₀ (eq_of_dist_eq_zero (by linarith) ▸ hmemB₂)
    · rw [h₂] at hg₂; exact hx₀y₂_fail hg₂
    · have h01 : dist y₀ x₁ = 2 * δ / 3 := by
        have h := hg₀.dist_eq hmemA₀; rw [dist_comm y₀ x₀, hx₀y₀, hx₁x₀] at h; linarith
      have h20 : dist x₂ y₀ = 4 * δ / 3 := by
        have h := hg₀.dist_eq hmemA₂; rw [dist_comm y₀ x₂, hx₁x₂] at h; linarith
      exact no_gate_pair_of_dists (by linarith) (by linarith) (hBg x₂ (Or.inl hmemA₂))
  · rw [h₀] at hg₀
    have h := hg₀.dist_eq hmemA₀
    rw [dist_comm y₀ x₀, hx₀y₀, dist_comm x₂ x₀, hx₀x₂] at h
    exact Set.disjoint_left.mp hdisj hmemA₂ (eq_of_dist_eq_zero (by linarith) ▸ hmemB₀)

end GateSetClosedRemark

/-! ### Sharp Repaired Distance-Separation Theorems -/

section SeparationTheorems

variable {X : Type*} [MetricSpace X]

private lemma setDist_add_dist_sub_two_mul_le {δ : ℝ} {A Y B : Set X}
    (hA : IsDeltaClosed δ A) (hY : IsDeltaClosed δ Y) (hB : IsDeltaClosed δ B)
    (hAY : Disjoint A Y) (hYB : Disjoint Y B)
    {u v : X} (hu : u ∈ gateImage Y hY.isGated A) (hv : v ∈ gateImage Y hY.isGated B)
    (huv : 2 * δ < dist u v) :
    setDist A Y + setDist Y B + (dist u v - 2 * δ) ≤ setDist A B := by
  obtain ⟨a₁, ha₁⟩ := gateImage_nonempty A hA.isGated hB.nonempty
  let b₁ := gate B hB.isGated a₁
  have hgb₁ : gate A hA.isGated b₁ = a₁ := gate_gate_of_mem_gateImage hA.isGated hB.isGated ha₁
  have hab₁ : dist a₁ b₁ = setDist A B := dist_gate_eq_setDist hA.isGated hB.isGated ha₁
  let y₁ := gate Y hY.isGated a₁
  let y₂ := gate Y hY.isGated b₁
  have hy₁ : y₁ ∈ gateImage Y hY.isGated A :=
    gate_mem_gateImage Y hY.isGated (gateImage_subset A hA.isGated B ha₁)
  have hy₂ : y₂ ∈ gateImage Y hY.isGated B :=
    gate_mem_gateImage Y hY.isGated (gate_mem B hB.isGated a₁)
  have huy₁ : dist u y₁ ≤ δ := dist_le_delta_of_mem_gateImage hY hA hAY.symm hu hy₁
  have hvy₂ : dist v y₂ ≤ δ := dist_le_delta_of_mem_gateImage hY hB hYB hv hy₂
  let a₀ := gate A hA.isGated u
  let b₀ := gate B hB.isGated v
  have hga₀ : gate Y hY.isGated a₀ = u := gate_gate_of_mem_gateImage hY.isGated hA.isGated hu
  have hgb₀ : gate Y hY.isGated b₀ = v := gate_gate_of_mem_gateImage hY.isGated hB.isGated hv
  have ha₀u : dist a₀ u = setDist A Y := by
    rw [dist_comm a₀ u]
    exact (dist_gate_eq_setDist hY.isGated hA.isGated hu).trans (setDist_comm Y A)
  have hb₀v : dist b₀ v = setDist Y B := by
    rw [dist_comm b₀ v]; exact dist_gate_eq_setDist hY.isGated hB.isGated hv
  have htri1 : dist u v ≤ dist u y₂ + dist y₂ v := dist_triangle u y₂ v
  have htri2 : dist u v ≤ dist u y₁ + dist y₁ v := dist_triangle u y₁ v
  have hgt1 : δ < dist u y₂ := by rw [dist_comm y₂ v] at htri1; linarith
  have hgt2 : δ < dist y₁ v := by linarith
  have ha₀b₁ : dist a₀ b₁ = dist a₀ u + dist u y₂ + dist y₂ b₁ := by
    simpa only [hga₀] using hY.dist_eq_of_gt_delta (b₁ := a₀) (b₂ := b₁) (by rwa [hga₀])
  have ha₁b₀ : dist a₁ b₀ = dist a₁ y₁ + dist y₁ v + dist v b₀ := by
    simpa only [hgb₀] using hY.dist_eq_of_gt_delta (b₁ := a₁) (b₂ := b₀) (by rwa [hgb₀])
  have heq_A1 : dist b₁ a₀ = dist b₁ a₁ + dist a₁ a₀ := by
    have h := dist_eq_dist_gate_add A hA.isGated b₁ (gate_mem A hA.isGated u); rwa [hgb₁] at h
  have heq_A2 : dist u a₁ = dist u a₀ + dist a₀ a₁ :=
    dist_eq_dist_gate_add A hA.isGated u (gateImage_subset A hA.isGated B ha₁)
  have heq_Y1 : dist a₁ u = dist a₁ y₁ + dist y₁ u :=
    dist_eq_dist_gate_add Y hY.isGated a₁ (gateImage_subset Y hY.isGated A hu)
  have heq_B1 : dist a₁ b₀ = dist a₁ b₁ + dist b₁ b₀ :=
    dist_eq_dist_gate_add B hB.isGated a₁ (gate_mem B hB.isGated v)
  have heq_B2 : dist v b₁ = dist v b₀ + dist b₀ b₁ :=
    dist_eq_dist_gate_add B hB.isGated v (gate_mem B hB.isGated a₁)
  have heq_Y2 : dist b₁ v = dist b₁ y₂ + dist y₂ v :=
    dist_eq_dist_gate_add Y hY.isGated b₁ (gateImage_subset Y hY.isGated B hv)
  rw [dist_comm b₁ a₀, dist_comm b₁ a₁, dist_comm a₁ a₀] at heq_A1
  rw [dist_comm u a₁, dist_comm u a₀] at heq_A2
  rw [dist_comm y₁ u] at heq_Y1
  rw [dist_comm v b₁, dist_comm v b₀, dist_comm b₀ b₁] at heq_B2
  rw [dist_comm b₁ y₂, dist_comm y₂ v] at heq_Y2
  rw [dist_comm v b₀] at ha₁b₀
  rw [dist_comm y₂ v] at htri1
  linarith

/-- Sharp repaired distance-separation theorem at threshold $2\delta$: for $\delta$-closed
subsets $A, Y, B$ of a metric space with
$A$ and $B$ disjoint from $Y$, if $d_Y^\pi(A, B) > 2\delta$, then
$d(A, Y) + d(Y, B) + (d_Y^\pi(A, B) - 2\delta) \le d(A, B)$ and in particular
$d(A, Y) + d(Y, B) < d(A, B)$. -/
theorem closedSetsBetween_two_mul_delta {δ : ℝ} {A Y B : Set X}
    (hA : IsDeltaClosed δ A) (hY : IsDeltaClosed δ Y) (hB : IsDeltaClosed δ B)
    (hAY : Disjoint A Y) (hYB : Disjoint Y B)
    (hgt : 2 * δ < projDist Y hY.isGated A B) :
    setDist A Y + setDist Y B + (projDist Y hY.isGated A B - 2 * δ) ≤ setDist A B ∧
    setDist A Y + setDist Y B < setDist A B := by
  have hδ : 0 ≤ δ := hA.nonneg_of_disjoint hY hAY
  let PA := gateImage Y hY.isGated A
  let PB := gateImage Y hY.isGated B
  have hne : (PA ∪ PB).Nonempty :=
    (gateImage_nonempty Y hY.isGated hA.nonempty).mono subset_union_left
  have hex : ∃ u ∈ PA, ∃ v ∈ PB, 2 * δ < dist u v := by
    by_contra hall; push Not at hall
    have hle : Metric.diam (PA ∪ PB) ≤ 2 * δ := by
      refine Metric.diam_le_of_forall_dist_le (by linarith) fun x hx y hy ↦ ?_
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · linarith [dist_le_delta_of_mem_gateImage hY hA hAY.symm hx hy]
      · exact hall x hx y hy
      · rw [dist_comm]; exact hall y hy x hx
      · linarith [dist_le_delta_of_mem_gateImage hY hB hYB hx hy]
    exact hgt.not_ge hle
  obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := hex
  have hbase : setDist A Y + setDist Y B ≤ setDist A B := by
    linarith [setDist_add_dist_sub_two_mul_le hA hY hB hAY hYB hu₀ hv₀ huv₀]
  have hdiam : Metric.diam (PA ∪ PB) ≤ setDist A B - setDist A Y - setDist Y B + 2 * δ := by
    refine Metric.diam_le_of_forall_dist_le_of_nonempty hne fun u hu v hv ↦ ?_
    by_cases hle : dist u v ≤ 2 * δ
    · linarith
    · have hgt_uv : 2 * δ < dist u v := not_le.mp hle
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · linarith [dist_le_delta_of_mem_gateImage hY hA hAY.symm hu hv]
      · linarith [setDist_add_dist_sub_two_mul_le hA hY hB hAY hYB hu hv hgt_uv]
      · rw [dist_comm] at hgt_uv ⊢
        linarith [setDist_add_dist_sub_two_mul_le hA hY hB hAY hYB hv hu hgt_uv]
      · linarith [dist_le_delta_of_mem_gateImage hY hB hYB hu hv]
  have hmain : setDist A Y + setDist Y B + (projDist Y hY.isGated A B - 2 * δ) ≤ setDist A B := by
    rw [projDist_def]; linarith
  exact ⟨hmain, by linarith⟩

/-- Repaired distance-separation theorem at threshold $3\delta$: for $\delta$-closed subsets $A,
Y, B$ of a metric space with
$A$ and $B$ disjoint from $Y$, if $d_Y^\pi(A, B) > 3\delta$, then
$d(A, Y) + d(Y, B) + \delta < d(A, B)$. -/
theorem closedSetsBetween_three_mul_delta {δ : ℝ} {A Y B : Set X}
    (hA : IsDeltaClosed δ A) (hY : IsDeltaClosed δ Y) (hB : IsDeltaClosed δ B)
    (hAY : Disjoint A Y) (hYB : Disjoint Y B)
    (hgt : 3 * δ < projDist Y hY.isGated A B) :
    setDist A Y + setDist Y B + δ < setDist A B := by
  have hδ : 0 ≤ δ := hA.nonneg_of_disjoint hY hAY
  linarith [(closedSetsBetween_two_mul_delta hA hY hB hAY hYB (by linarith)).1]

end SeparationTheorems

/-! ### Hyperbolic Product Criterion and Counterexample Infrastructure -/

section CounterexampleCriteria

private lemma four_point_proj_le {X Z : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Z] (π : Z → X) (hX : Metric.IsDeltaHyperbolic X 0)
    (hle : ∀ z₁ z₂ : Z, dist (π z₁) (π z₂) ≤ dist z₁ z₂) (p₁ p₂ p₃ p₄ : Z) :
    dist (π p₁) (π p₃) + dist (π p₂) (π p₄) ≤
      max (dist p₁ p₂ + dist p₃ p₄) (dist p₁ p₄ + dist p₂ p₃) := by
  have h := hX.four_point (π p₁) (π p₂) (π p₃) (π p₄)
  rw [mul_zero, add_zero] at h
  rcases max_choice (dist (π p₁) (π p₂) + dist (π p₃) (π p₄))
    (dist (π p₁) (π p₄) + dist (π p₂) (π p₃)) with hm | hm
  · rw [hm] at h; exact h.trans ((add_le_add (hle p₁ p₂) (hle p₃ p₄)).trans (le_max_left _ _))
  · rw [hm] at h; exact h.trans ((add_le_add (hle p₁ p₄) (hle p₂ p₃)).trans (le_max_right _ _))

/-- If $X$ and $Y$ are $0$-hyperbolic pseudometric spaces and every pair of points in $Y$ has
distance at most $2\delta$ ($\delta \ge 0$), then the $\ell^\infty$ product $X \times Y$ is Gromov
$\delta$-hyperbolic. -/
theorem isDeltaHyperbolic_prod_of_zero_of_dist_le {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {δ : ℝ} (hδ : 0 ≤ δ)
    (hX : Metric.IsDeltaHyperbolic X 0) (hY : Metric.IsDeltaHyperbolic Y 0)
    (hdiam : ∀ y₁ y₂ : Y, dist y₁ y₂ ≤ 2 * δ) :
    Metric.IsDeltaHyperbolic (X × Y) δ := by
  rw [Metric.isDeltaHyperbolic_iff_four_point]
  refine ⟨hδ, fun p₁ p₂ p₃ p₄ ↦ ?_⟩
  have hfpX := four_point_proj_le Prod.fst hX (fun _ _ ↦ le_max_left _ _) p₁ p₂ p₃ p₄
  have hfpY := four_point_proj_le Prod.snd hY (fun _ _ ↦ le_max_right _ _) p₁ p₂ p₃ p₄
  rw [Prod.dist_eq, Prod.dist_eq]
  have hd13 := hdiam p₁.2 p₃.2; have hd24 := hdiam p₂.2 p₄.2
  have hnn13 : 0 ≤ dist p₁.1 p₃.1 := dist_nonneg
  have hnn24 : 0 ≤ dist p₂.1 p₄.1 := dist_nonneg
  rcases max_choice (dist p₁.1 p₃.1) (dist p₁.2 p₃.2) with h1 | h1 <;>
  rcases max_choice (dist p₂.1 p₄.1) (dist p₂.2 p₄.2) with h2 | h2 <;>
  rw [h1, h2] <;> linarith

/-- Every gated subset of diameter bounded by $\delta$ is $\delta$-closed. -/
lemma isDeltaClosed_of_isGated_of_diam_le {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    {A : Set X} (hA : IsGated A) (hdiam : ∀ a₁ ∈ A, ∀ a₂ ∈ A, dist a₁ a₂ ≤ δ) :
    IsDeltaClosed δ A :=
  isDeltaClosed_iff.mpr ⟨hA, fun _ _ g₁ g₂ _ _ hg₁ hg₂ hgt ↦
    False.elim (hgt.not_ge (hdiam g₁ hg₁.mem g₂ hg₂.mem))⟩

/-- Three-point criterion for $\delta$-closedness when adjacent points lie within $\delta$ and
opposite-endpoint gates decompose distances. -/
lemma isDeltaClosed_triple_of_gates {X : Type*} [PseudoMetricSpace X] {δ : ℝ} (hδ : 0 ≤ δ)
    {u w v : X} (hY : IsGated ({u, w, v} : Set X))
    (huw : dist u w ≤ δ) (hwv : dist w v ≤ δ)
    (huv : ∀ ⦃b₁ b₂ : X⦄, b₁ ∉ ({u, w, v} : Set X) → b₂ ∉ ({u, w, v} : Set X) →
      IsGate ({u, w, v} : Set X) b₁ u → IsGate ({u, w, v} : Set X) b₂ v →
      dist b₁ b₂ = dist b₁ u + dist u v + dist v b₂) :
    IsDeltaClosed δ ({u, w, v} : Set X) := by
  refine isDeltaClosed_iff.mpr ⟨hY, fun b₁ b₂ g₁ g₂ hb₁ hb₂ hg₁ hg₂ hgt ↦ ?_⟩
  have h1 : g₁ = u ∨ g₁ = w ∨ g₁ = v := by simpa using hg₁.mem
  have h2 : g₂ = u ∨ g₂ = w ∨ g₂ = v := by simpa using hg₂.mem
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    (rw [h1] at hg₁ hgt ⊢; rw [h2] at hg₂ hgt ⊢)
  · simp [dist_self] at hgt; linarith
  · linarith
  · exact huv hb₁ hb₂ hg₁ hg₂
  · rw [dist_comm] at hgt; linarith
  · simp [dist_self] at hgt; linarith
  · linarith
  · have h := huv hb₂ hb₁ hg₂ hg₁
    rw [dist_comm b₁ b₂, dist_comm b₁ v, dist_comm v u, dist_comm u b₂]; linarith
  · rw [dist_comm] at hgt; linarith
  · simp [dist_self] at hgt; linarith

private def natAbsDiff (m n : ℕ) : ℕ := (m - n) + (n - m)
private lemma natAbsDiff_self (m : ℕ) : natAbsDiff m m = 0 := by simp [natAbsDiff]
private lemma natAbsDiff_comm (m n : ℕ) : natAbsDiff m n = natAbsDiff n m := by
  simp only [natAbsDiff, add_comm]
private lemma natAbsDiff_triangle (m n k : ℕ) :
    natAbsDiff m k ≤ natAbsDiff m n + natAbsDiff n k := by simp only [natAbsDiff]; omega

private lemma natAbsDiff_cast_real (m n : ℕ) : (natAbsDiff m n : ℝ) = dist (m : ℝ) (n : ℝ) := by
  rw [Real.dist_eq, natAbsDiff]
  rcases le_total m n with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

private def natPathLen : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, w) :: xs => w + natPathLen xs

private def natCommonPrefixLen : List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ
  | [], _ | _, [] => 0
  | (a, w) :: xs, (b, v) :: ys =>
    if a = b then if w = v then w + natCommonPrefixLen xs ys else min w v else 0

private lemma natCommonPrefixLen_self : ∀ l : List (ℕ × ℕ), natCommonPrefixLen l l = natPathLen l
  | [] => rfl
  | (_, _) :: xs => by
    simp only [natCommonPrefixLen, natPathLen, ↓reduceIte, natCommonPrefixLen_self xs]

private lemma natCommonPrefixLen_comm :
    ∀ l₁ l₂ : List (ℕ × ℕ), natCommonPrefixLen l₁ l₂ = natCommonPrefixLen l₂ l₁
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | (a, w) :: xs, (b, v) :: ys => by
    simp only [natCommonPrefixLen]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]
      by_cases hwv : w = v
      · subst hwv; simp only [↓reduceIte, natCommonPrefixLen_comm xs ys]
      · simp only [hwv, Ne.symm hwv, ↓reduceIte, min_comm]
    · simp only [hab, Ne.symm hab, ↓reduceIte]

private lemma natCommonPrefixLen_le_left :
    ∀ l₁ l₂ : List (ℕ × ℕ), natCommonPrefixLen l₁ l₂ ≤ natPathLen l₁
  | [], _ => le_rfl
  | _ :: _, [] => Nat.zero_le _
  | (_, w) :: xs, (_, v) :: ys => by
    simp only [natCommonPrefixLen, natPathLen]
    split_ifs
    · exact Nat.add_le_add_left (natCommonPrefixLen_le_left xs ys) w
    · exact (min_le_left w v).trans (Nat.le_add_right w _)
    · exact Nat.zero_le _

private lemma min_natCommonPrefixLen_le :
    ∀ l₁ l₂ l₃ : List (ℕ × ℕ),
      min (natCommonPrefixLen l₁ l₂) (natCommonPrefixLen l₂ l₃) ≤ natCommonPrefixLen l₁ l₃
  | [], _, _ | _, [], _ | _ :: _, _ :: _, [] => by simp [natCommonPrefixLen]
  | (a, w) :: xs, (b, v) :: ys, (c, u) :: zs => by
    simp only [natCommonPrefixLen]
    by_cases hab : a = b
    · subst hab
      by_cases hbc : a = c
      · subst hbc; simp only [↓reduceIte]
        by_cases hwv : w = v
        · subst hwv
          by_cases hvu : w = u
          · subst hvu; simp only [↓reduceIte]; have := min_natCommonPrefixLen_le xs ys zs; omega
          · simp only [hvu, ↓reduceIte]; omega
        · by_cases hvu : v = u
          · subst hvu; simp only [hwv, ↓reduceIte]; omega
          · by_cases hwu : w = u
            · subst hwu; simp only [hwv, Ne.symm hwv, ↓reduceIte]; omega
            · simp only [hwv, hvu, hwu, ↓reduceIte]; omega
      · simp only [hbc, ↓reduceIte]; omega
    · simp only [hab, ↓reduceIte]; omega

private def natTreeDist (l₁ l₂ : List (ℕ × ℕ)) : ℕ :=
  natPathLen l₁ + natPathLen l₂ - 2 * natCommonPrefixLen l₁ l₂

private lemma two_mul_natCommonPrefixLen_le (l₁ l₂ : List (ℕ × ℕ)) :
    2 * natCommonPrefixLen l₁ l₂ ≤ natPathLen l₁ + natPathLen l₂ := by
  have h1 := natCommonPrefixLen_le_left l₁ l₂
  have h2 := natCommonPrefixLen_comm l₁ l₂ ▸ natCommonPrefixLen_le_left l₂ l₁; omega

private lemma natTreeDist_self (l : List (ℕ × ℕ)) : natTreeDist l l = 0 := by
  simp only [natTreeDist, natCommonPrefixLen_self]; omega

private lemma natTreeDist_comm (l₁ l₂ : List (ℕ × ℕ)) :
    natTreeDist l₁ l₂ = natTreeDist l₂ l₁ := by
  simp only [natTreeDist, natCommonPrefixLen_comm l₁ l₂, add_comm]

private lemma natTreeDist_triangle (l₁ l₂ l₃ : List (ℕ × ℕ)) :
    natTreeDist l₁ l₃ ≤ natTreeDist l₁ l₂ + natTreeDist l₂ l₃ := by
  have h12 := two_mul_natCommonPrefixLen_le l₁ l₂
  have h23 := two_mul_natCommonPrefixLen_le l₂ l₃
  have h13 := two_mul_natCommonPrefixLen_le l₁ l₃
  have hu := min_natCommonPrefixLen_le l₁ l₂ l₃
  have h12' := natCommonPrefixLen_le_left l₁ l₂
  have h21' := natCommonPrefixLen_comm l₁ l₂ ▸ natCommonPrefixLen_le_left l₂ l₁
  have h23' := natCommonPrefixLen_le_left l₂ l₃
  simp only [natTreeDist]; omega

private lemma natTreeDist_four_point (l₁ l₂ l₃ l₄ : List (ℕ × ℕ)) :
    natTreeDist l₁ l₃ + natTreeDist l₂ l₄ ≤
      max (natTreeDist l₁ l₂ + natTreeDist l₃ l₄) (natTreeDist l₁ l₄ + natTreeDist l₂ l₃) := by
  have h12 := two_mul_natCommonPrefixLen_le l₁ l₂
  have h34 := two_mul_natCommonPrefixLen_le l₃ l₄
  have h14 := two_mul_natCommonPrefixLen_le l₁ l₄
  have h23 := two_mul_natCommonPrefixLen_le l₂ l₃
  have h13 := two_mul_natCommonPrefixLen_le l₁ l₃
  have h24 := two_mul_natCommonPrefixLen_le l₂ l₄
  have hu1 := min_natCommonPrefixLen_le l₁ l₂ l₃
  have hu2 := natCommonPrefixLen_comm l₄ l₃ ▸ min_natCommonPrefixLen_le l₁ l₄ l₃
  have hu3 := natCommonPrefixLen_comm l₂ l₁ ▸ min_natCommonPrefixLen_le l₂ l₁ l₄
  have hu4 := min_natCommonPrefixLen_le l₂ l₃ l₄
  simp only [natTreeDist]; omega

private def natMaxLineTreeDist {α : Type*} (f : α → ℕ) (path : α → List (ℕ × ℕ)) (x y : α) : ℕ :=
  max (natAbsDiff (f x) (f y)) (natTreeDist (path x) (path y))

private lemma natMaxLineTreeDist_self {α : Type*} (f : α → ℕ) (path : α → List (ℕ × ℕ)) (x : α) :
    natMaxLineTreeDist f path x x = 0 := by
  simp [natMaxLineTreeDist, natAbsDiff_self, natTreeDist_self]

private lemma natMaxLineTreeDist_comm {α : Type*} (f : α → ℕ) (path : α → List (ℕ × ℕ)) (x y : α) :
    natMaxLineTreeDist f path x y = natMaxLineTreeDist f path y x := by
  simp only [natMaxLineTreeDist, natAbsDiff_comm, natTreeDist_comm]

private lemma natMaxLineTreeDist_triangle {α : Type*} (f : α → ℕ) (path : α → List (ℕ × ℕ))
    (x y z : α) :
    natMaxLineTreeDist f path x z ≤
      natMaxLineTreeDist f path x y + natMaxLineTreeDist f path y z := by
  have h1 := natAbsDiff_triangle (f x) (f y) (f z)
  have h2 := natTreeDist_triangle (path x) (path y) (path z)
  simp only [natMaxLineTreeDist]; omega

@[instance_reducible]
private noncomputable def scaledTreePseudoMetric (s : ℝ) (hs : 0 ≤ s) :
    PseudoMetricSpace (List (ℕ × ℕ)) where
  dist l₁ l₂ := s * (natTreeDist l₁ l₂ : ℝ)
  dist_self l := by simp [natTreeDist_self]
  dist_comm l₁ l₂ := by simp only [natTreeDist_comm]
  dist_triangle l₁ l₂ l₃ := by
    have hR : (natTreeDist l₁ l₃ : ℝ) ≤ (natTreeDist l₁ l₂ : ℝ) + (natTreeDist l₂ l₃ : ℝ) := by
      exact_mod_cast natTreeDist_triangle l₁ l₂ l₃
    nlinarith

@[instance_reducible]
private noncomputable def scaledMaxLineTreeMetricSpace {α : Type*} (f : α → ℕ)
    (path : α → List (ℕ × ℕ)) {s : ℝ} (hs : 0 < s)
    (hinj : ∀ x y : α, natMaxLineTreeDist f path x y = 0 → x = y) : MetricSpace α where
  dist x y := s * (natMaxLineTreeDist f path x y : ℝ)
  dist_self x := by simp [natMaxLineTreeDist_self]
  dist_comm x y := by simp only [natMaxLineTreeDist_comm]
  dist_triangle x y z := by
    have hR : (natMaxLineTreeDist f path x z : ℝ) ≤
        (natMaxLineTreeDist f path x y : ℝ) + (natMaxLineTreeDist f path y z : ℝ) := by
      exact_mod_cast natMaxLineTreeDist_triangle f path x y z
    nlinarith
  eq_of_dist_eq_zero {x y} h :=
    hinj x y (Nat.cast_eq_zero.mp ((mul_eq_zero.mp h).elim (fun hs0 ↦ False.elim (hs.ne' hs0)) id))

private lemma isDeltaHyperbolic_scaledMaxLineTree {α : Type*} (f : α → ℕ)
    (path : α → List (ℕ × ℕ)) {s δ : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ) (D : ℕ)
    (hinj : ∀ x y : α, natMaxLineTreeDist f path x y = 0 → x = y)
    (hD : ∀ x y : α, natTreeDist (path x) (path y) ≤ D) (hsD : s * (D : ℝ) ≤ 2 * δ) :
    @Metric.IsDeltaHyperbolic α (scaledMaxLineTreeMetricSpace f path hs hinj).toPseudoMetricSpace
      δ := by
  let _ : MetricSpace α := scaledMaxLineTreeMetricSpace f path hs hinj
  let S : Set (List (ℕ × ℕ)) := {l | ∃ x : α, l = path x}
  let _ : PseudoMetricSpace (List (ℕ × ℕ)) := scaledTreePseudoMetric s hs.le
  have hT0 : Metric.IsDeltaHyperbolic (List (ℕ × ℕ)) 0 := by
    rw [Metric.isDeltaHyperbolic_iff_four_point]
    refine ⟨le_rfl, fun l₁ l₂ l₃ l₄ ↦ ?_⟩
    have hR : (natTreeDist l₁ l₃ : ℝ) + (natTreeDist l₂ l₄ : ℝ) ≤
        max ((natTreeDist l₁ l₂ : ℝ) + (natTreeDist l₃ l₄ : ℝ))
          ((natTreeDist l₁ l₄ : ℝ) + (natTreeDist l₂ l₃ : ℝ)) := by
      exact_mod_cast natTreeDist_four_point l₁ l₂ l₃ l₄
    change s * _ + s * _ ≤ max (s * _ + s * _) (s * _ + s * _) + 2 * 0
    have hmul := mul_le_mul_of_nonneg_left hR hs.le
    rw [mul_add, mul_max_of_nonneg _ _ hs.le, mul_add, mul_add] at hmul; linarith
  have hProd : Metric.IsDeltaHyperbolic (ℝ × S) δ :=
    isDeltaHyperbolic_prod_of_zero_of_dist_le hδ Metric.isDeltaHyperbolic_real_zero
      (hT0.subtype S) fun ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ ↦ by
        have hxy : (natTreeDist (path x) (path y) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD x y
        change s * (natTreeDist (path x) (path y) : ℝ) ≤ 2 * δ; nlinarith
  have hisom : Isometry (fun x : α ↦ ((s * (f x : ℝ) : ℝ), (⟨path x, x, rfl⟩ : S))) :=
    Isometry.of_dist_eq fun x y ↦ by
      rw [Prod.dist_eq]
      have h1 : dist (s * (f x : ℝ)) (s * (f y : ℝ)) = s * (natAbsDiff (f x) (f y) : ℝ) := by
        rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hs, ← Real.dist_eq, natAbsDiff_cast_real]
      change max (dist (s * (f x : ℝ)) (s * (f y : ℝ))) (s * (natTreeDist (path x) (path y) : ℝ)) =
        s * (natMaxLineTreeDist f path x y : ℝ)
      rw [h1, ← mul_max_of_nonneg _ _ hs.le]; simp only [natMaxLineTreeDist, Nat.cast_max]
  exact hisom.isDeltaHyperbolic hProd

end CounterexampleCriteria

/-! ### Counterexamples and Boundary Sharpness -/

section SeparationCounterexamples

private def sixPtX : Fin 6 → ℕ := ![0, 5, 6, 11, 6, 11]
private def sixPtY : Fin 6 → ℕ := ![0, 0, 0, 0, 5, 5]
private def sixPtNatDist (i j : Fin 6) : ℕ :=
  natAbsDiff (sixPtX i) (sixPtX j) + natAbsDiff (sixPtY i) (sixPtY j)

@[instance_reducible]
private noncomputable def sixPtMetricSpace {δ : ℝ} (hδ : 0 < δ) : MetricSpace (Fin 6) where
  dist i j := (δ / 5) * (sixPtNatDist i j : ℝ)
  dist_self i := by simp [sixPtNatDist, natAbsDiff_self]
  dist_comm i j := by simp only [sixPtNatDist, natAbsDiff_comm]
  dist_triangle i j k := by
    have h1 := natAbsDiff_triangle (sixPtX i) (sixPtX j) (sixPtX k)
    have h2 := natAbsDiff_triangle (sixPtY i) (sixPtY j) (sixPtY k)
    have hR : (sixPtNatDist i k : ℝ) ≤ (sixPtNatDist i j : ℝ) + (sixPtNatDist j k : ℝ) := by
      exact_mod_cast show sixPtNatDist i k ≤ sixPtNatDist i j + sixPtNatDist j k by
        simp only [sixPtNatDist]; omega
    nlinarith
  eq_of_dist_eq_zero {i j} h := by
    have h0 : sixPtNatDist i j = 0 :=
      Nat.cast_eq_zero.mp ((mul_eq_zero.mp h).elim (fun hs ↦ by linarith) id)
    revert h0; fin_cases i <;> fin_cases j <;> decide

private lemma isDeltaHyperbolic_sixPt {δ : ℝ} (hδ : 0 < δ) :
    @Metric.IsDeltaHyperbolic (Fin 6) (sixPtMetricSpace hδ).toPseudoMetricSpace δ := by
  let _ : MetricSpace (Fin 6) := sixPtMetricSpace hδ
  have h := Metric.isDeltaHyperbolic_of_dist_sandwich (X := Fin 6) (Y := ℝ)
    (f := fun i : Fin 6 ↦ (δ / 5) * (sixPtX i : ℝ)) (C := δ) (δ := 0) hδ.le
    (fun i j ↦ by
      change dist ((δ / 5) * (sixPtX i : ℝ)) ((δ / 5) * (sixPtX j : ℝ)) ≤
        (δ / 5) * (sixPtNatDist i j : ℝ)
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < δ / 5),
        ← Real.dist_eq, ← natAbsDiff_cast_real]
      have hle : (natAbsDiff (sixPtX i) (sixPtX j) : ℝ) ≤ (sixPtNatDist i j : ℝ) := by
        exact_mod_cast Nat.le_add_right _ _
      nlinarith)
    (fun i j ↦ by
      change (δ / 5) * (sixPtNatDist i j : ℝ) ≤
        dist ((δ / 5) * (sixPtX i : ℝ)) ((δ / 5) * (sixPtX j : ℝ)) + δ
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < δ / 5),
        ← Real.dist_eq, ← natAbsDiff_cast_real]
      have hy : natAbsDiff (sixPtY i) (sixPtY j) ≤ 5 := by fin_cases i <;> fin_cases j <;> decide
      have hyR : (natAbsDiff (sixPtY i) (sixPtY j) : ℝ) ≤ 5 := by exact_mod_cast hy
      simp only [sixPtNatDist, Nat.cast_add]; nlinarith)
    Metric.isDeltaHyperbolic_real_zero
  simpa only [zero_add] using h

private abbrev finScaledDistOk {n : ℕ} (k : ℕ) (pX pZ : Fin n → Bool) (u w v : Fin n)
    (gX gY gZ : Fin n → Fin n) (iL iR aXY bXY aYZ bYZ aXZ bXZ : Fin n)
    (cProj cXY cYZ cXZ : ℕ) (d : Fin n → Fin n → ℕ) : Prop :=
  0 < k ∧ (∃ i, pX i = true) ∧ (∃ i, pZ i = true) ∧
  (∀ i, pX i = true → i ≠ u ∧ i ≠ w ∧ i ≠ v) ∧ (∀ i, pZ i = true → i ≠ u ∧ i ≠ w ∧ i ≠ v) ∧
  (∀ i, pX i = true → pZ i = false) ∧ (∀ i, pX (gX i) = true) ∧
  (∀ i a : Fin n, pX a = true → d i a = d i (gX i) + d (gX i) a) ∧
  (∀ a₁ a₂ : Fin n, pX a₁ = true → pX a₂ = true → d a₁ a₂ ≤ k) ∧ (∀ i, pZ (gZ i) = true) ∧
  (∀ i a : Fin n, pZ a = true → d i a = d i (gZ i) + d (gZ i) a) ∧
  (∀ a₁ a₂ : Fin n, pZ a₁ = true → pZ a₂ = true → d a₁ a₂ ≤ k) ∧
  (∀ i, gY i = u ∨ gY i = w ∨ gY i = v) ∧
  (∀ i a : Fin n, (a = u ∨ a = w ∨ a = v) → d i a = d i (gY i) + d (gY i) a) ∧
  d u w ≤ k ∧ d w v ≤ k ∧ d u v = cProj ∧
  (∀ p q : Fin n, (p = u ∨ p = w ∨ p = v) → (q = u ∨ q = w ∨ q = v) → d p q ≤ cProj) ∧
  (∀ b₁ b₂ : Fin n, ¬(b₁ = u ∨ b₁ = w ∨ b₁ = v) → ¬(b₂ = u ∨ b₂ = w ∨ b₂ = v) →
    gY b₁ = u → gY b₂ = v → b₁ = iL ∧ b₂ = iR) ∧
  d iL iR = d iL u + d u v + d v iR ∧ (pX iL = true ∧ gY iL = u) ∧ (pZ iR = true ∧ gY iR = v) ∧
  (pX aXY = true ∧ (bXY = u ∨ bXY = w ∨ bXY = v) ∧ d aXY bXY = cXY) ∧
  (∀ a b : Fin n, pX a = true → (b = u ∨ b = w ∨ b = v) → cXY ≤ d a b) ∧
  ((aYZ = u ∨ aYZ = w ∨ aYZ = v) ∧ pZ bYZ = true ∧ d aYZ bYZ = cYZ) ∧
  (∀ a b : Fin n, (a = u ∨ a = w ∨ a = v) → pZ b = true → cYZ ≤ d a b) ∧
  (pX aXZ = true ∧ pZ bXZ = true ∧ d aXZ bXZ = cXZ) ∧
  (∀ a b : Fin n, pX a = true → pZ b = true → cXZ ≤ d a b)

private lemma finScaledDist_sets {n : ℕ} [M : MetricSpace (Fin n)] {δ : ℝ} (hδ : 0 < δ)
    (k : ℕ) (pX pZ : Fin n → Bool) (u w v : Fin n)
    (gX gY gZ : Fin n → Fin n) (iL iR aXY bXY aYZ bYZ aXZ bXZ : Fin n)
    (cProj cXY cYZ cXZ : ℕ) (d : Fin n → Fin n → ℕ)
    (hdist_eq : ∀ i j : Fin n, dist i j = (δ / (k : ℝ)) * (d i j : ℝ))
    (hok : finScaledDistOk k pX pZ u w v gX gY gZ iL iR aXY bXY aYZ bYZ aXZ bXZ
      cProj cXY cYZ cXZ d) :
    ∃ (X Y Z : Set (Fin n)),
      Disjoint X Y ∧ Disjoint Y Z ∧ Disjoint X Z ∧
      IsDeltaClosed δ X ∧ IsDeltaClosed δ Z ∧
      ∃ hY : IsDeltaClosed δ Y,
        projDist Y hY.isGated X Z = (cProj : ℝ) / (k : ℝ) * δ ∧
        setDist X Y = (cXY : ℝ) / (k : ℝ) * δ ∧
        setDist Y Z = (cYZ : ℝ) / (k : ℝ) * δ ∧
        setDist X Z = (cXZ : ℝ) / (k : ℝ) * δ := by
  obtain ⟨hk, ⟨iX₀, hiX₀⟩, ⟨iZ₀, hiZ₀⟩, hdisjXY, hdisjYZ, hdisjXZ,
    hgX_mem, hgX, hdiamX, hgZ_mem, hgZ, hdiamZ, hgY_mem, hgY, hYuw, hYwv, hYuv, hYdiam,
    hgY_ends, hYiLR, ⟨hiL_X, hiL_g⟩, ⟨hiR_Z, hiR_g⟩,
    ⟨haXY, hbXY, hXY_eq⟩, hXY_le, ⟨haYZ, hbYZ, hYZ_eq⟩, hYZ_le,
    ⟨haXZ, hbXZ, hXZ_eq⟩, hXZ_le⟩ := hok
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let X : Set (Fin n) := {i | pX i = true}
  let Y : Set (Fin n) := {u, w, v}
  let Z : Set (Fin n) := {i | pZ i = true}
  have hmemY_iff : ∀ {a : Fin n}, a ∈ Y ↔ a = u ∨ a = w ∨ a = v := by simp [Y]
  have hXgate : ∀ i : Fin n, IsGate X i (gX i) := fun i ↦
    ⟨hgX_mem i, fun a ha ↦ by simp only [hdist_eq, hgX i a ha, Nat.cast_add]; ring⟩
  have hX : IsDeltaClosed δ X :=
    isDeltaClosed_of_isGated_of_diam_le ⟨⟨iX₀, hiX₀⟩, fun i ↦ ⟨_, hXgate i⟩⟩ fun a₁ ha₁ a₂ ha₂ ↦ by
      have hR : (d a₁ a₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdiamX a₁ a₂ ha₁ ha₂
      rw [hdist_eq, div_mul_eq_mul_div, div_le_iff₀ hkR]; nlinarith
  have hZgate : ∀ i : Fin n, IsGate Z i (gZ i) := fun i ↦
    ⟨hgZ_mem i, fun a ha ↦ by simp only [hdist_eq, hgZ i a ha, Nat.cast_add]; ring⟩
  have hZ : IsDeltaClosed δ Z :=
    isDeltaClosed_of_isGated_of_diam_le ⟨⟨iZ₀, hiZ₀⟩, fun i ↦ ⟨_, hZgate i⟩⟩ fun a₁ ha₁ a₂ ha₂ ↦ by
      have hR : (d a₁ a₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdiamZ a₁ a₂ ha₁ ha₂
      rw [hdist_eq, div_mul_eq_mul_div, div_le_iff₀ hkR]; nlinarith
  have hYgate : ∀ i : Fin n, IsGate Y i (gY i) := fun i ↦
    ⟨hmemY_iff.mpr (hgY_mem i), fun a ha ↦ by
      simp only [hdist_eq, hgY i a (hmemY_iff.mp ha), Nat.cast_add]; ring⟩
  have hY : IsDeltaClosed δ Y := by
    refine isDeltaClosed_triple_of_gates hδ.le ⟨⟨u, by simp⟩, fun i ↦ ⟨_, hYgate i⟩⟩
      (by have hR : (d u w : ℝ) ≤ (k : ℝ) := by exact_mod_cast hYuw
          rw [hdist_eq, div_mul_eq_mul_div, div_le_iff₀ hkR]; nlinarith)
      (by have hR : (d w v : ℝ) ≤ (k : ℝ) := by exact_mod_cast hYwv
          rw [hdist_eq, div_mul_eq_mul_div, div_le_iff₀ hkR]; nlinarith)
      fun b₁ b₂ hb₁ hb₂ hgb₁ hgb₂ ↦ ?_
    obtain ⟨rfl, rfl⟩ := hgY_ends b₁ b₂ (hb₁ ∘ hmemY_iff.mpr) (hb₂ ∘ hmemY_iff.mpr)
      ((hYgate b₁).unique hgb₁) ((hYgate b₂).unique hgb₂)
    simp only [hdist_eq, hYiLR, Nat.cast_add]; ring
  have hproj : projDist Y hY.isGated X Z = (cProj : ℝ) / (k : ℝ) * δ := by
    refine projDist_eq_of_mem_le hY.isGated
      (Or.inl ⟨iL, hiL_X, (gate_eq_of_isGate hY.isGated (hYgate iL)).trans hiL_g⟩)
      (Or.inr ⟨iR, hiR_Z, (gate_eq_of_isGate hY.isGated (hYgate iR)).trans hiR_g⟩)
      (by rw [hdist_eq, hYuv]; ring) fun p hp q hq ↦ ?_
    have hpY := hmemY_iff.mp (hp.elim (fun h ↦ gateImage_subset Y hY.isGated X h)
      (fun h ↦ gateImage_subset Y hY.isGated Z h))
    have hqY := hmemY_iff.mp (hq.elim (fun h ↦ gateImage_subset Y hY.isGated X h)
      (fun h ↦ gateImage_subset Y hY.isGated Z h))
    have hR : (d p q : ℝ) ≤ (cProj : ℝ) := by exact_mod_cast hYdiam p q hpY hqY
    rw [hdist_eq, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hkR]
    nlinarith
  have hsd : ∀ {A B : Set (Fin n)} {a₀ b₀ : Fin n} {c : ℕ},
      a₀ ∈ A → b₀ ∈ B → d a₀ b₀ = c → (∀ a ∈ A, ∀ b ∈ B, c ≤ d a b) →
      setDist A B = (c : ℝ) / (k : ℝ) * δ := fun {_ _ _ _ c} ha₀ hb₀ heq hle ↦
    setDist_eq_of_mem_le ha₀ hb₀ (by rw [hdist_eq, heq]; ring) fun a ha b hb ↦ by
      have hR : (c : ℝ) ≤ (d a b : ℝ) := by exact_mod_cast hle a ha b hb
      rw [hdist_eq, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hkR]
      nlinarith
  refine ⟨X, Y, Z,
    Set.disjoint_left.mpr fun i hiX hiY ↦ by
      rcases hmemY_iff.mp hiY with rfl | rfl | rfl
      · exact (hdisjXY i hiX).1 rfl
      · exact (hdisjXY i hiX).2.1 rfl
      · exact (hdisjXY i hiX).2.2 rfl,
    Set.disjoint_left.mpr fun i hiY hiZ ↦ by
      rcases hmemY_iff.mp hiY with rfl | rfl | rfl
      · exact (hdisjYZ i hiZ).1 rfl
      · exact (hdisjYZ i hiZ).2.1 rfl
      · exact (hdisjYZ i hiZ).2.2 rfl,
    Set.disjoint_left.mpr fun i hiX hiZ ↦ by simp [Z, hdisjXZ i hiX] at hiZ,
    hX, hZ, hY, hproj,
    hsd haXY (hmemY_iff.mpr hbXY) hXY_eq (fun a ha b hb ↦ hXY_le a b ha (hmemY_iff.mp hb)),
    hsd (hmemY_iff.mpr haYZ) hbYZ hYZ_eq (fun a ha b hb ↦ hYZ_le a b (hmemY_iff.mp ha) hb),
    hsd haXZ hbXZ hXZ_eq (fun a ha b hb ↦ hXZ_le a b ha hb)⟩

private lemma finLineTree_witness_core {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (k : ℕ) (pX pZ : Fin n → Bool) (u w v : Fin n)
    (gX gY gZ : Fin n → Fin n) (iL iR aXY bXY aYZ bYZ aXZ bXZ : Fin n)
    (cProj cXY cYZ cXZ : ℕ) (f : Fin n → ℕ) (path : Fin n → List (ℕ × ℕ))
    (htree : (∀ i j : Fin n, natMaxLineTreeDist f path i j = 0 → i = j) ∧
      (∀ i j : Fin n, natTreeDist (path i) (path j) ≤ 2 * k))
    (hok : finScaledDistOk k pX pZ u w v gX gY gZ iL iR aXY bXY aYZ bYZ aXZ bXZ
      cProj cXY cYZ cXZ (natMaxLineTreeDist f path)) :
    ∃ (M : MetricSpace (Fin n)) (X Y Z : Set (Fin n)),
      @Metric.IsDeltaHyperbolic _ M.toPseudoMetricSpace δ ∧
      Disjoint X Y ∧ Disjoint Y Z ∧ Disjoint X Z ∧
      @IsDeltaClosed _ M.toPseudoMetricSpace δ X ∧
      @IsDeltaClosed _ M.toPseudoMetricSpace δ Z ∧
      ∃ hY : @IsDeltaClosed _ M.toPseudoMetricSpace δ Y,
        @projDist _ M.toPseudoMetricSpace Y hY.isGated X Z = (cProj : ℝ) / (k : ℝ) * δ ∧
        @setDist _ M.toPseudoMetricSpace X Y = (cXY : ℝ) / (k : ℝ) * δ ∧
        @setDist _ M.toPseudoMetricSpace Y Z = (cYZ : ℝ) / (k : ℝ) * δ ∧
        @setDist _ M.toPseudoMetricSpace X Z = (cXZ : ℝ) / (k : ℝ) * δ := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hok.1
  have hs : 0 < δ / (k : ℝ) := div_pos hδ hkR
  let M : MetricSpace (Fin n) := scaledMaxLineTreeMetricSpace f path hs htree.1
  obtain ⟨X, Y, Z, hsets⟩ := finScaledDist_sets (M := M) hδ k pX pZ u w v gX gY gZ
    iL iR aXY bXY aYZ bYZ aXZ bXZ cProj cXY cYZ cXZ (natMaxLineTreeDist f path) (fun _ _ ↦ rfl) hok
  refine ⟨M, X, Y, Z,
    isDeltaHyperbolic_scaledMaxLineTree f path hs hδ.le (2 * k) htree.1 htree.2 ?_, hsets⟩
  push_cast; rw [div_mul_eq_mul_div, div_le_iff₀ hkR]; linarith

/-- Six-point Gromov $\delta$-hyperbolic counterexample at threshold $\delta$: for every
$\delta > 0$, there is a 6-point $\delta$-hyperbolic metric space on `Fin 6` containing pairwise
disjoint $\delta$-closed subsets $X = \{0\}$, $Y = \{1, 2, 3\}$, and $Z = \{4, 5\}$ with
$d_Y^\pi(X, Z) = \frac{6}{5}\delta > \delta$ and $d(X, Y) = d(Y, Z) = \delta$, yet
$d(X, Z) = \frac{11}{5}\delta < 3\delta = d(X, Y) + d(Y, Z) + \delta$. -/
theorem counterexample_closedSetsBetween_sixPt {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : MetricSpace (Fin 6)) (X Y Z : Set (Fin 6)),
      @Metric.IsDeltaHyperbolic _ M.toPseudoMetricSpace δ ∧
      Disjoint X Y ∧ Disjoint Y Z ∧ Disjoint X Z ∧
      @IsDeltaClosed _ M.toPseudoMetricSpace δ X ∧
      @IsDeltaClosed _ M.toPseudoMetricSpace δ Z ∧
      ∃ hY : @IsDeltaClosed _ M.toPseudoMetricSpace δ Y,
        @projDist _ M.toPseudoMetricSpace Y hY.isGated X Z = 6 / 5 * δ ∧
        δ < @projDist _ M.toPseudoMetricSpace Y hY.isGated X Z ∧
        @setDist _ M.toPseudoMetricSpace X Y = δ ∧
        @setDist _ M.toPseudoMetricSpace Y Z = δ ∧
        @setDist _ M.toPseudoMetricSpace X Z = 11 / 5 * δ ∧
        @setDist _ M.toPseudoMetricSpace X Z <
          @setDist _ M.toPseudoMetricSpace X Y + @setDist _ M.toPseudoMetricSpace Y Z + δ := by
  let M : MetricSpace (Fin 6) := sixPtMetricSpace hδ
  obtain ⟨X, Y, Z, hXY, hYZ, hXZ, hX, hZ, hY, hproj, hdXY, hdYZ, hdXZ⟩ :=
    finScaledDist_sets (M := M) hδ 5 (fun i ↦ decide (i.1 < 1)) (fun i ↦ decide (4 ≤ i.1)) 1 2 3
      ![0, 0, 0, 0, 0, 0] ![1, 1, 2, 3, 2, 3] ![4, 4, 4, 5, 4, 5]
      0 5 0 1 2 4 0 4 6 5 5 11 sixPtNatDist (fun _ _ ↦ rfl)
      (by (repeat' refine And.intro (by decide) ?_); decide)
  norm_num at hproj hdXY hdYZ hdXZ
  exact ⟨M, X, Y, Z, isDeltaHyperbolic_sixPt hδ, hXY, hYZ, hXZ, hX, hZ, hY,
    hproj, by linarith, hdXY, hdYZ, hdXZ, by linarith⟩

private def ninePt55F : Fin 9 → ℕ := ![5, 0, 3, 5, 8, 11, 11, 13, 16]
private def ninePt55Path : Fin 9 → List (ℕ × ℕ)
  | 0 => [(1, 2), (0, 1), (0, 2)] | 1 => [] | 2 => [(1, 2), (0, 1)]
  | 3 => [(0, 2), (0, 3)] | 4 => [(0, 2)] | 5 => [(0, 2), (1, 3)]
  | 6 => [(1, 2), (1, 1), (0, 2)] | 7 => [(1, 2), (1, 1)] | 8 => []

private def ninePt53F : Fin 9 → ℕ := ![5, 0, 3, 5, 8, 11, 9, 11, 14]
private def ninePt53Path : Fin 9 → List (ℕ × ℕ)
  | 0 => [(2, 2), (0, 1), (0, 1), (1, 1), (0, 2)] | 1 => [(2, 2)]
  | 2 => [(2, 2), (0, 1), (0, 1), (1, 1)]
  | 3 => [(0, 3)] | 4 => [] | 5 => [(1, 3)]
  | 6 => [(2, 2), (0, 1), (0, 1), (0, 1)] | 7 => [(2, 2), (0, 1)] | 8 => []

/-- Nine-point Gromov $\delta$-hyperbolic counterexample showing $d(X, Z) \ge d(X, Y) + d(Y, Z)$
also fails at threshold $\delta$: for every $\delta > 0$, there exist pairwise disjoint
$\delta$-closed subsets $X, Y, Z$ of a $\delta$-hyperbolic space on `Fin 9` with
$d_Y^\pi(X, Z) = \frac{6}{5}\delta > \delta$ and $d(X, Y) = d(Y, Z) = \delta$, yet
$d(X, Z) = \frac{6}{5}\delta < 2\delta = d(X, Y) + d(Y, Z)$. -/
theorem counterexample_closedSetsBetween_below_sum {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : MetricSpace (Fin 9)) (X Y Z : Set (Fin 9)),
      @Metric.IsDeltaHyperbolic _ M.toPseudoMetricSpace δ ∧
      Disjoint X Y ∧ Disjoint Y Z ∧ Disjoint X Z ∧
      @IsDeltaClosed _ M.toPseudoMetricSpace δ X ∧
      @IsDeltaClosed _ M.toPseudoMetricSpace δ Z ∧
      ∃ hY : @IsDeltaClosed _ M.toPseudoMetricSpace δ Y,
        @projDist _ M.toPseudoMetricSpace Y hY.isGated X Z = 6 / 5 * δ ∧
        δ < @projDist _ M.toPseudoMetricSpace Y hY.isGated X Z ∧
        @setDist _ M.toPseudoMetricSpace X Y = δ ∧
        @setDist _ M.toPseudoMetricSpace Y Z = δ ∧
        @setDist _ M.toPseudoMetricSpace X Z = 6 / 5 * δ ∧
        @setDist _ M.toPseudoMetricSpace X Z <
          @setDist _ M.toPseudoMetricSpace X Y + @setDist _ M.toPseudoMetricSpace Y Z := by
  obtain ⟨M, X, Y, Z, hhyp, hXY, hYZ, hXZ, hX, hZ, hY, hproj, hdXY, hdYZ, hdXZ⟩ :=
    finLineTree_witness_core hδ 5 (fun i ↦ decide (i.1 < 3)) (fun i ↦ decide (6 ≤ i.1)) 3 4 5
      ![0, 1, 2, 1, 2, 2, 0, 0, 0] ![4, 3, 4, 3, 4, 5, 4, 4, 5] ![6, 6, 6, 7, 7, 8, 6, 7, 8]
      1 8 1 3 4 7 0 6 6 5 5 6 ninePt55F ninePt55Path (by decide)
      (by (repeat' refine And.intro (by decide) ?_); decide)
  norm_num at hproj hdXY hdYZ hdXZ
  exact ⟨M, X, Y, Z, hhyp, hXY, hYZ, hXZ, hX, hZ, hY, hproj, by linarith,
    hdXY, hdYZ, hdXZ, by linarith⟩

/-- Nine-point Gromov $\delta$-hyperbolic counterexample showing even $d(X, Z) \ge d(X, Y)$ fails
at threshold $\delta$: for every $\delta > 0$, there exist pairwise disjoint $\delta$-closed
subsets $X, Y, Z$ of a $\delta$-hyperbolic space on `Fin 9` with
$d_Y^\pi(X, Z) = \frac{6}{5}\delta > \delta$, $d(X, Y) = \delta$, and
$d(Y, Z) = \frac{3}{5}\delta$, yet $d(X, Z) = \frac{4}{5}\delta < \delta = d(X, Y)$. -/
theorem counterexample_closedSetsBetween_below_left {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : MetricSpace (Fin 9)) (X Y Z : Set (Fin 9)),
      @Metric.IsDeltaHyperbolic _ M.toPseudoMetricSpace δ ∧
      Disjoint X Y ∧ Disjoint Y Z ∧ Disjoint X Z ∧
      @IsDeltaClosed _ M.toPseudoMetricSpace δ X ∧
      @IsDeltaClosed _ M.toPseudoMetricSpace δ Z ∧
      ∃ hY : @IsDeltaClosed _ M.toPseudoMetricSpace δ Y,
        @projDist _ M.toPseudoMetricSpace Y hY.isGated X Z = 6 / 5 * δ ∧
        δ < @projDist _ M.toPseudoMetricSpace Y hY.isGated X Z ∧
        @setDist _ M.toPseudoMetricSpace X Y = δ ∧
        @setDist _ M.toPseudoMetricSpace Y Z = 3 / 5 * δ ∧
        @setDist _ M.toPseudoMetricSpace X Z = 4 / 5 * δ ∧
        @setDist _ M.toPseudoMetricSpace X Z < @setDist _ M.toPseudoMetricSpace X Y := by
  obtain ⟨M, X, Y, Z, hhyp, hXY, hYZ, hXZ, hX, hZ, hY, hproj, hdXY, hdYZ, hdXZ⟩ :=
    finLineTree_witness_core hδ 5 (fun i ↦ decide (i.1 < 3)) (fun i ↦ decide (6 ≤ i.1)) 3 4 5
      ![0, 1, 2, 1, 2, 2, 0, 0, 0] ![4, 3, 4, 3, 4, 5, 4, 4, 5] ![6, 6, 6, 7, 7, 8, 6, 7, 8]
      1 8 1 3 4 7 0 6 6 5 3 4 ninePt53F ninePt53Path (by decide)
      (by (repeat' refine And.intro (by decide) ?_); decide)
  norm_num at hproj hdXY hdYZ hdXZ
  exact ⟨M, X, Y, Z, hhyp, hXY, hYZ, hXZ, hX, hZ, hY, hproj, by linarith,
    hdXY, hdYZ, hdXZ, by linarith⟩

private def sharpSevenF : Fin 7 → ℕ := ![0, 1, 1, 2, 3, 3, 4]
private def sharpSevenPath : Fin 7 → List (ℕ × ℕ) := fun i ↦ [(0, ![1, 2, 0, 1, 0, 2, 1] i)]

/-- Boundary sharpness at $d_Y^\pi(X, Z) = 2\delta$: for every $\delta > 0$, there is a 7-point
Gromov $\delta$-hyperbolic metric space on `Fin 7` with pairwise disjoint $\delta$-closed subsets
$X, Y, Z$ satisfying $d_Y^\pi(X, Z) = 2\delta$ and $d(X, Z) = 2\delta = d(X, Y) + d(Y, Z)$, so
strict inequality $d(X, Z) > d(X, Y) + d(Y, Z)$ requires $d_Y^\pi(X, Z) > 2\delta$. -/
theorem sharpness_closedSetsBetween_at_two_mul_delta {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : MetricSpace (Fin 7)) (X Y Z : Set (Fin 7)),
      @Metric.IsDeltaHyperbolic _ M.toPseudoMetricSpace δ ∧
      Disjoint X Y ∧ Disjoint Y Z ∧ Disjoint X Z ∧
      @IsDeltaClosed _ M.toPseudoMetricSpace δ X ∧
      @IsDeltaClosed _ M.toPseudoMetricSpace δ Z ∧
      ∃ hY : @IsDeltaClosed _ M.toPseudoMetricSpace δ Y,
        @projDist _ M.toPseudoMetricSpace Y hY.isGated X Z = 2 * δ ∧
        @setDist _ M.toPseudoMetricSpace X Y = δ ∧
        @setDist _ M.toPseudoMetricSpace Y Z = δ ∧
        @setDist _ M.toPseudoMetricSpace X Z =
          @setDist _ M.toPseudoMetricSpace X Y + @setDist _ M.toPseudoMetricSpace Y Z := by
  obtain ⟨M, X, Y, Z, hhyp, hXY, hYZ, hXZ, hX, hZ, hY, hproj, hdXY, hdYZ, hdXZ⟩ :=
    finLineTree_witness_core hδ 1 (fun i ↦ decide (i.1 < 2)) (fun i ↦ decide (5 ≤ i.1)) 2 3 4
      ![0, 1, 0, 1, 1, 1, 1] ![2, 3, 2, 3, 4, 3, 4] ![5, 5, 5, 5, 6, 5, 6]
      0 6 0 2 3 5 1 5 2 1 1 2 sharpSevenF sharpSevenPath (by decide)
      (by (repeat' refine And.intro (by decide) ?_); decide)
  norm_num at hproj hdXY hdYZ hdXZ
  exact ⟨M, X, Y, Z, hhyp, hXY, hYZ, hXZ, hX, hZ, hY, hproj, hdXY, hdYZ, by linarith⟩

end SeparationCounterexamples

end Papers.arxiv_2502_14813
