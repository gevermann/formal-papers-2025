module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ramesh Prasad Panda, "On finite groups whose power graphs satisfy certain connectivity
conditions", arXiv:2504.00571 (v1), https://arxiv.org/abs/2504.00571v1. Original paper copyright
(c) 2025 Ramesh Prasad Panda, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See Papers/arxiv_2504_00571/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CyclicConnectivity
public import PaperLib.Combinatorics.SimpleGraph.VertexCutset
public import PaperLib.GroupTheory.PowerGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Papers.arxiv_2504_00571.CyclicSeparability
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Cyclic Separability and Connectivity of Power Graphs of Dihedral Groups

This module formalizes the dihedral group part of Section 2.2 ("Noncyclic groups") of Ramesh Prasad
Panda, *On finite groups whose power graphs satisfy certain connectivity conditions*
(`arXiv:2504.00571v1`), analyzing the power graphs of dihedral groups $D_{2n}$ (`DihedralGroup n`):

1. **Dihedral power-graph decomposition**: proves every reflection `DihedralGroup.sr i` is a
   maximal involution (`dihedral_isMaximalInvolution_sr`) with open neighborhood `{1}`
   (`dihedral_neighborSet_powerGraph_sr`), establishes the covering decomposition
   `dihedral_univ_eq_rotations_union_iUnion_zpowers_sr`, and constructs the explicit
   proper-power-graph isomorphism `dihedralPowerGraphComplOneIso`
   ($\mathcal{P}(D_{2n}^*) \cong \mathcal{P}(C_n^*) + n K_1$).
2. **Reduction to cyclic groups and full cyclic-separability characterization**: proves
   `isCyclicallySeparable_powerGraph_dihedralGroup_iff_zmod` and
   `cyclicVertexConnectivity_powerGraph_dihedralGroup_eq_zmod`, and composes with the cyclic-group
   characterization in `Papers.arxiv_2504_00571.CyclicSeparability` to obtain the full
   characterization `isCyclicallySeparable_powerGraph_dihedralGroup_iff` (conditions (i)–(iii) for
   all $n \ge 3$).
3. **Strict separation $\kappa(\mathcal{P}(D_{2n})) \neq c\kappa(\mathcal{P}(D_{2n}))$**: proves
   that `{1}` is a vertex cutset (`isVertexCutset_powerGraph_dihedralGroup_singleton_one`),
   $\kappa(\mathcal{P}(D_{2n})) = 1$ (`vertexConnectivity_powerGraph_dihedralGroup`), and
   $\kappa(\mathcal{P}(D_{2n})) \neq c\kappa(\mathcal{P}(D_{2n}))$
   (`vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_dihedralGroup_of_one_le`,
   `vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_dihedralGroup`), alongside an
   intended-domain witness on `DihedralGroup 18` ($D_{36}$).

All results are proved under standard Lean axioms.

## Main declarations

- **Dihedral decomposition**: `dihedral_isMaximalInvolution_sr`, `dihedral_coe_zpowers_sr`,
  `dihedral_neighborSet_powerGraph_sr`, `dihedral_univ_eq_rotations_union_iUnion_zpowers_sr`,
  `dihedralPowerGraphComplOneIso`, `dihedralPowerGraphComplOneIso_def`,
  `dihedralPowerGraphComplOneIso_apply_r`, `dihedralPowerGraphComplOneIso_apply_sr`,
  `dihedralPowerGraphComplOneIso_symm_apply_inl`, `dihedralPowerGraphComplOneIso_symm_apply_inr`.
- **Cyclic separability characterization**:
  `isCyclicallySeparable_powerGraph_dihedralGroup_iff_zmod`,
  `cyclicVertexConnectivity_powerGraph_dihedralGroup_eq_zmod`,
  `isCyclicallySeparable_powerGraph_dihedralGroup_iff_of_pos`,
  `isCyclicallySeparable_powerGraph_dihedralGroup_iff`.
- **Connectivity separation and witness**:
  `isVertexCutset_powerGraph_dihedralGroup_singleton_one`,
  `vertexConnectivity_powerGraph_dihedralGroup`,
  `vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_dihedralGroup_of_one_le`,
  `vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_dihedralGroup`,
  `isCyclicallySeparable_powerGraph_dihedralGroup_eighteen`.

## Source correspondence

Section 2.2 (`arXiv:2504.00571v1`, `main.tex` lines 578–619 and 669–679): `\label{DihedralEq}`,
`\label{dihedral1}` (`dihedralPowerGraphComplOneIso`), Theorem 2.11
`\label{thmdihedral}` (`isCyclicallySeparable_powerGraph_dihedralGroup_iff_zmod`,
`isCyclicallySeparable_powerGraph_dihedralGroup_iff`), and the dihedral part of Theorem 2.13
($\kappa(\mathcal{P}(D_{2n})) = 1 \neq c\kappa(\mathcal{P}(D_{2n}))$,
`vertexConnectivity_powerGraph_dihedralGroup`,
`vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_dihedralGroup`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2504_00571

open scoped SimpleGraph

/-! ### 1. Dihedral Group Power-Graph Decomposition -/

section DihedralDecomposition

variable {n : ℕ}

/-- Every reflection `DihedralGroup.sr i` in `DihedralGroup n` is a maximal involution: it has
order `2` and generates a maximal cyclic subgroup. -/
theorem dihedral_isMaximalInvolution_sr (i : ZMod n) :
    Group.IsMaximalInvolution (DihedralGroup.sr i) := by
  refine Group.isMaximalInvolution_iff_forall_zpowers_eq.mpr ⟨DihedralGroup.orderOf_sr i, ?_⟩
  intro y hy
  rcases y with j | j
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy
    rw [DihedralGroup.r_zpow] at hk
    exact (nomatch hk)
  · rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hy with h1 | heq
    · exact (TauCeti.dihedralSr_ne_one i h1).elim
    · rw [heq]

/-- The cyclic subgroup generated by a reflection `DihedralGroup.sr i` has underlying set
`{1, DihedralGroup.sr i}`. -/
theorem dihedral_coe_zpowers_sr (i : ZMod n) :
    (Subgroup.zpowers (DihedralGroup.sr i) : Set (DihedralGroup n)) =
      {1, DihedralGroup.sr i} := by
  ext g
  simp [TauCeti.mem_zpowers_dihedralSr_iff]

/-- Every reflection `DihedralGroup.sr i` has open neighborhood `{1}` in the power graph
`Group.powerGraph (DihedralGroup n)`. -/
theorem dihedral_neighborSet_powerGraph_sr (i : ZMod n) :
    (Group.powerGraph (DihedralGroup n)).neighborSet (DihedralGroup.sr i) = {1} :=
  Group.neighborSet_powerGraph_of_isMaximalInvolution (dihedral_isMaximalInvolution_sr i)

/-- Every element of `DihedralGroup n` belongs either to the rotation subgroup
`TauCeti.dihedralRotations n` or to one of the two-element reflection subgroups
`Subgroup.zpowers (DihedralGroup.sr i)`. -/
theorem dihedral_univ_eq_rotations_union_iUnion_zpowers_sr (n : ℕ) :
    (Set.univ : Set (DihedralGroup n)) =
      (TauCeti.dihedralRotations n : Set (DihedralGroup n)) ∪
        ⋃ i : ZMod n, (Subgroup.zpowers (DihedralGroup.sr i) : Set (DihedralGroup n)) := by
  ext g
  simp only [Set.mem_univ, Set.mem_union, SetLike.mem_coe, Set.mem_iUnion, true_iff]
  rcases g with i | i
  · exact Or.inl (TauCeti.r_mem_dihedralRotations i)
  · exact Or.inr ⟨i, Subgroup.mem_zpowers _⟩

private lemma mem_zpowers_r_iff_ofAdd {i j : ZMod n} :
    DihedralGroup.r i ∈ Subgroup.zpowers (DihedralGroup.r j) ↔
      Multiplicative.ofAdd i ∈ Subgroup.zpowers (Multiplicative.ofAdd j) := by
  simp only [Subgroup.mem_zpowers_iff, DihedralGroup.r_zpow, DihedralGroup.r.injEq,
    ← ofAdd_zsmul, Multiplicative.ofAdd.injective.eq_iff, zsmul_eq_mul, mul_comm j]

/-- Graph isomorphism between the proper power graph of `DihedralGroup n` (induced on the
complement of `{1}`) and the disjoint sum of the proper power graph of `Multiplicative (ZMod n)`
with the edgeless graph on `ZMod n` ($\mathcal{P}(D_{2n}^*) \cong \mathcal{P}(C_n^*) + n K_1$). -/
def dihedralPowerGraphComplOneIso (n : ℕ) :
    (Group.powerGraph (DihedralGroup n)).induce ({1} : Set (DihedralGroup n))ᶜ ≃g
      ((Group.powerGraph (Multiplicative (ZMod n))).induce
        ({1} : Set (Multiplicative (ZMod n)))ᶜ) ⊕g (⊥ : SimpleGraph (ZMod n)) where
  toFun x :=
    match h : x.1 with
    | DihedralGroup.r i =>
      Sum.inl ⟨Multiplicative.ofAdd i, fun hi ↦ by
        have hi0 : i = 0 := Multiplicative.ofAdd.injective (by simpa using hi)
        exact x.2 (by rw [h, hi0, DihedralGroup.r_zero]; rfl)⟩
    | DihedralGroup.sr i => Sum.inr i
  invFun
    | Sum.inl y =>
      ⟨DihedralGroup.r (Multiplicative.toAdd y.1), fun h0 ↦ by
        have hy0 : Multiplicative.toAdd y.1 = 0 :=
          DihedralGroup.r.inj (Set.mem_singleton_iff.mp h0)
        exact y.2 (by rw [Set.mem_singleton_iff, ← ofAdd_toAdd y.1, hy0, ofAdd_zero])⟩
    | Sum.inr i => ⟨DihedralGroup.sr i, TauCeti.dihedralSr_ne_one i⟩
  left_inv := by rintro ⟨i | i, hx⟩ <;> rfl
  right_inv := by rintro (⟨y, hy⟩ | i) <;> rfl
  map_rel_iff' := by
    rintro ⟨i | i, hx⟩ ⟨j | j, hy⟩
    · change (Group.powerGraph (Multiplicative (ZMod n))).Adj
          (Multiplicative.ofAdd i) (Multiplicative.ofAdd j) ↔
        (Group.powerGraph (DihedralGroup n)).Adj (DihedralGroup.r i) (DihedralGroup.r j)
      simp only [Group.powerGraph_adj, ne_eq, Multiplicative.ofAdd.injective.eq_iff,
        DihedralGroup.r.injEq, mem_zpowers_r_iff_ofAdd]
    · refine ⟨fun h ↦ (nomatch h), fun hadj ↦ (hx ?_).elim⟩
      exact Group.eq_one_of_powerGraph_adj_of_isMaximalInvolution
        (dihedral_isMaximalInvolution_sr j) (SimpleGraph.induce_adj.mp hadj).symm
    · refine ⟨fun h ↦ (nomatch h), fun hadj ↦ (hy ?_).elim⟩
      exact Group.eq_one_of_powerGraph_adj_of_isMaximalInvolution
        (dihedral_isMaximalInvolution_sr i) (SimpleGraph.induce_adj.mp hadj)
    · refine ⟨fun h ↦ (nomatch h), fun hadj ↦ ?_⟩
      exact (TauCeti.dihedralSr_ne_one j (Group.eq_one_of_powerGraph_adj_of_isMaximalInvolution
        (dihedral_isMaximalInvolution_sr i) (SimpleGraph.induce_adj.mp hadj))).elim

/-- Definitional underlying function of `dihedralPowerGraphComplOneIso`. -/
lemma dihedralPowerGraphComplOneIso_def (n : ℕ)
    (x : (({1} : Set (DihedralGroup n))ᶜ : Set (DihedralGroup n))) :
    dihedralPowerGraphComplOneIso n x =
      match h : x.1 with
      | DihedralGroup.r i =>
        Sum.inl ⟨Multiplicative.ofAdd i, fun hi ↦ by
          have hi0 : i = 0 := Multiplicative.ofAdd.injective (by simpa using hi)
          exact x.2 (by rw [h, hi0, DihedralGroup.r_zero]; rfl)⟩
      | DihedralGroup.sr i => Sum.inr i := by
  rfl

/-- Evaluation of `dihedralPowerGraphComplOneIso` on a rotation element. -/
@[simp, grind =]
theorem dihedralPowerGraphComplOneIso_apply_r (i : ZMod n)
    (hi : DihedralGroup.r i ∈ ({1} : Set (DihedralGroup n))ᶜ) :
    dihedralPowerGraphComplOneIso n ⟨DihedralGroup.r i, hi⟩ =
      Sum.inl ⟨Multiplicative.ofAdd i, fun h1 ↦ by
        have hi0 : i = 0 := Multiplicative.ofAdd.injective (by simpa using h1)
        exact hi (by rw [hi0, DihedralGroup.r_zero]; rfl)⟩ := by
  rfl

/-- Evaluation of `dihedralPowerGraphComplOneIso` on a reflection element. -/
@[simp, grind =]
theorem dihedralPowerGraphComplOneIso_apply_sr (i : ZMod n)
    (hi : DihedralGroup.sr i ∈ ({1} : Set (DihedralGroup n))ᶜ) :
    dihedralPowerGraphComplOneIso n ⟨DihedralGroup.sr i, hi⟩ = Sum.inr i := by
  rfl

/-- Evaluation of the inverse of `dihedralPowerGraphComplOneIso` on the cyclic summand. -/
@[simp, grind =]
theorem dihedralPowerGraphComplOneIso_symm_apply_inl
    (y : (({1} : Set (Multiplicative (ZMod n)))ᶜ : Set (Multiplicative (ZMod n)))) :
    ((dihedralPowerGraphComplOneIso n).symm (Sum.inl y) : DihedralGroup n) =
      DihedralGroup.r (Multiplicative.toAdd y.1) := by
  rfl

/-- Evaluation of the inverse of `dihedralPowerGraphComplOneIso` on the edgeless summand. -/
@[simp, grind =]
theorem dihedralPowerGraphComplOneIso_symm_apply_inr (i : ZMod n) :
    ((dihedralPowerGraphComplOneIso n).symm (Sum.inr i) : DihedralGroup n) =
      DihedralGroup.sr i := by
  rfl

end DihedralDecomposition

/-! ### 2. Reduction to Cyclic Groups and Cyclic Separability Characterization -/

section DihedralReduction

private def sumBotInduceComplIso {V W : Type*} (H : SimpleGraph V) (T : Set (V ⊕ W)) :
    (H ⊕g (⊥ : SimpleGraph W)).induce Tᶜ ≃g
      (H.induce (Sum.inl ⁻¹' T)ᶜ) ⊕g (⊥ : SimpleGraph ((Sum.inr ⁻¹' T)ᶜ : Set W)) where
  toFun x :=
    match hx : x.1 with
    | Sum.inl v => Sum.inl ⟨v, fun hv ↦ x.2 (hx ▸ hv)⟩
    | Sum.inr w => Sum.inr ⟨w, fun hw ↦ x.2 (hx ▸ hw)⟩
  invFun
    | Sum.inl v => ⟨Sum.inl v.1, v.2⟩
    | Sum.inr w => ⟨Sum.inr w.1, w.2⟩
  left_inv := by rintro ⟨v | w, hx⟩ <;> rfl
  right_inv := by rintro (⟨v, hv⟩ | ⟨w, hw⟩) <;> rfl
  map_rel_iff' := by
    rintro ⟨u | u, hx⟩ ⟨v | v, hy⟩
    · exact Iff.rfl
    · exact ⟨fun h ↦ (nomatch h), fun h ↦ (nomatch h)⟩
    · exact ⟨fun h ↦ (nomatch h), fun h ↦ (nomatch h)⟩
    · exact ⟨fun h ↦ (nomatch h), fun h ↦ (nomatch h)⟩

private def sumBotLeftProj {α β : Type*} {K : SimpleGraph α} (u : α) :
    K ⊕g (⊥ : SimpleGraph β) →g K where
  toFun
    | Sum.inl x => x
    | Sum.inr _ => u
  map_rel' {x y} hadj := by
    rcases x with a | b <;> rcases y with c | d
    · exact hadj
    · exact (nomatch hadj)
    · exact (nomatch hadj)
    · exact (nomatch hadj)

private def sumInlHom {α β : Type*} (K : SimpleGraph α) : K →g K ⊕g (⊥ : SimpleGraph β) where
  toFun := Sum.inl
  map_rel' h := h

private lemma reachable_sum_bot_inl_iff {α β : Type*} {K : SimpleGraph α} {u v : α} :
    (K ⊕g (⊥ : SimpleGraph β)).Reachable (Sum.inl u) (Sum.inl v) ↔ K.Reachable u v :=
  ⟨fun h ↦ h.map (sumBotLeftProj u), fun h ↦ h.map (sumInlHom K)⟩

private lemma exists_isCycle_sum_bot_inl_iff {α β : Type*} {K : SimpleGraph α} {u : α} :
    (∃ c : (K ⊕g (⊥ : SimpleGraph β)).Walk (Sum.inl u) (Sum.inl u), c.IsCycle) ↔
      ∃ c : K.Walk u u, c.IsCycle := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_,
    fun ⟨c, hc⟩ ↦ ⟨c.map (sumInlHom K), hc.map Sum.inl_injective⟩⟩
  have hstay : ∀ {x y : α ⊕ β} (q : (K ⊕g (⊥ : SimpleGraph β)).Walk x y),
      x ∈ Set.range Sum.inl → ∀ z ∈ q.support, z ∈ Set.range Sum.inl := by
    intro x y q
    induction q with
    | nil =>
      intro hx z hz
      simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      exact hz ▸ hx
    | @cons x₁ x₂ x₃ hstep rest ih =>
      rintro ⟨a₁, rfl⟩ z hz
      rcases x₂ with a₂ | b₂
      · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun h ↦ h ▸ ⟨a₁, rfl⟩) (ih ⟨a₂, rfl⟩ z)
      · exact (nomatch hstep)
  have hmap : (c.map (sumBotLeftProj u)).map (sumInlHom K) = c := by
    apply SimpleGraph.Walk.ext_support
    rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_map, List.map_map]
    exact (List.map_congr_left fun z hz ↦ by
      obtain ⟨a, rfl⟩ := hstay c ⟨u, rfl⟩ z hz; rfl).trans (List.map_id _)
  rw [← hmap] at hc
  exact ⟨c.map (sumBotLeftProj u),
    (SimpleGraph.Walk.isCycle_map_iff_of_injective Sum.inl_injective).mp hc⟩

private lemma not_exists_isCycle_sum_bot_inr {α β : Type*} {K : SimpleGraph α} (w : β) :
    ¬ ∃ c : (K ⊕g (⊥ : SimpleGraph β)).Walk (Sum.inr w) (Sum.inr w), c.IsCycle := by
  rintro ⟨c, hc⟩
  cases c with
  | nil => exact hc.not_nil .nil
  | @cons _ y _ hstep _ => rcases y with a | b <;> exact (nomatch hstep)

private lemma isCyclicVertexCutset_sum_bot_iff {V W : Type*} (H : SimpleGraph V)
    (T : Set (V ⊕ W)) :
    (H ⊕g (⊥ : SimpleGraph W)).IsCyclicVertexCutset T ↔
      H.IsCyclicVertexCutset (Sum.inl ⁻¹' T) := by
  let S : Set V := Sum.inl ⁻¹' T
  let R : Set W := Sum.inr ⁻¹' T
  let e := sumBotInduceComplIso H T
  rw [SimpleGraph.isCyclicVertexCutset_iff_exists_cycles,
    SimpleGraph.isCyclicVertexCutset_iff_exists_cycles]
  constructor
  · rintro ⟨u, v, c₁, c₂, hc₁, hc₂, hnr⟩
    have hc₁' : ∃ c : ((H.induce Sᶜ) ⊕g (⊥ : SimpleGraph (Rᶜ : Set W))).Walk (e u) (e u),
        c.IsCycle := ⟨c₁.map e.toHom, hc₁.map e.injective⟩
    have hc₂' : ∃ c : ((H.induce Sᶜ) ⊕g (⊥ : SimpleGraph (Rᶜ : Set W))).Walk (e v) (e v),
        c.IsCycle := ⟨c₂.map e.toHom, hc₂.map e.injective⟩
    rcases heu : e u with u₀ | w₁ <;> rcases hev : e v with v₀ | w₂
    · rw [heu] at hc₁'; rw [hev] at hc₂'
      obtain ⟨c₁₀, hc₁₀⟩ := exists_isCycle_sum_bot_inl_iff.mp hc₁'
      obtain ⟨c₂₀, hc₂₀⟩ := exists_isCycle_sum_bot_inl_iff.mp hc₂'
      refine ⟨u₀, v₀, c₁₀, c₂₀, hc₁₀, hc₂₀, fun hr ↦ hnr ?_⟩
      obtain ⟨p⟩ := reachable_sum_bot_inl_iff (β := (Rᶜ : Set W)).mpr hr
      rw [← heu, ← hev] at p
      exact ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)⟩
    · rw [hev] at hc₂'; exact (not_exists_isCycle_sum_bot_inr w₂ hc₂').elim
    · rw [heu] at hc₁'; exact (not_exists_isCycle_sum_bot_inr w₁ hc₁').elim
    · rw [heu] at hc₁'; exact (not_exists_isCycle_sum_bot_inr w₁ hc₁').elim
  · rintro ⟨u, v, c₁, c₂, hc₁, hc₂, hnr⟩
    obtain ⟨c₁', hc₁'⟩ := exists_isCycle_sum_bot_inl_iff (β := (Rᶜ : Set W)).mpr ⟨c₁, hc₁⟩
    obtain ⟨c₂', hc₂'⟩ := exists_isCycle_sum_bot_inl_iff (β := (Rᶜ : Set W)).mpr ⟨c₂, hc₂⟩
    refine ⟨e.symm (Sum.inl u), e.symm (Sum.inl v),
      c₁'.map e.symm.toHom, c₂'.map e.symm.toHom,
      hc₁'.map e.symm.injective, hc₂'.map e.symm.injective, fun ⟨p⟩ ↦ hnr ?_⟩
    exact reachable_sum_bot_inl_iff.mp
      ⟨(p.map e.toHom).copy (e.apply_symm_apply _) (e.apply_symm_apply _)⟩

private lemma isCyclicallySeparable_sum_bot_iff {V W : Type*} (H : SimpleGraph V) :
    (H ⊕g (⊥ : SimpleGraph W)).IsCyclicallySeparable ↔ H.IsCyclicallySeparable := by
  rw [SimpleGraph.isCyclicallySeparable_iff, SimpleGraph.isCyclicallySeparable_iff]
  refine ⟨fun ⟨T, hT⟩ ↦ ⟨Sum.inl ⁻¹' T, (isCyclicVertexCutset_sum_bot_iff H T).mp hT⟩, ?_⟩
  rintro ⟨S, hS⟩
  refine ⟨Sum.inl '' S, (isCyclicVertexCutset_sum_bot_iff H (Sum.inl '' S)).mpr ?_⟩
  rwa [Set.preimage_image_eq S Sum.inl_injective]

private lemma cyclicVertexConnectivity_sum_bot {V W : Type*} (H : SimpleGraph V) :
    (H ⊕g (⊥ : SimpleGraph W)).cyclicVertexConnectivity = H.cyclicVertexConnectivity := by
  rw [SimpleGraph.cyclicVertexConnectivity_def, SimpleGraph.cyclicVertexConnectivity_def]
  refine le_antisymm (le_iInf₂ fun S hS ↦ ?_) (le_iInf₂ fun T hT ↦ ?_)
  · have hS' : (H ⊕g (⊥ : SimpleGraph W)).IsCyclicVertexCutset (Sum.inl '' S) := by
      rw [isCyclicVertexCutset_sum_bot_iff, Set.preimage_image_eq S Sum.inl_injective]
      exact hS
    exact (iInf₂_le (Sum.inl '' S) hS').trans_eq (Sum.inl_injective.encard_image S)
  · have hle : (Sum.inl ⁻¹' T).encard ≤ T.encard := by
      rw [← Sum.inl_injective.encard_image (Sum.inl ⁻¹' T)]
      exact Set.encard_le_encard (Set.image_preimage_subset Sum.inl T)
    exact (iInf₂_le (Sum.inl ⁻¹' T) ((isCyclicVertexCutset_sum_bot_iff H T).mp hT)).trans hle

private lemma forall_adj_singleton_one {G : Type*} [Group G] :
    ∀ d ∈ ({1} : Set G), ∀ v : G, v ≠ d → (Group.powerGraph G).Adj d v := by
  intro d hd v hv
  rw [Set.mem_singleton_iff.mp hd] at hv ⊢
  exact Group.powerGraph_adj_one_left.mpr hv

/-- For every `n : ℕ`, the power graph of `DihedralGroup n` is cyclically separable if and only if
the power graph of `Multiplicative (ZMod n)` is cyclically separable. -/
theorem isCyclicallySeparable_powerGraph_dihedralGroup_iff_zmod (n : ℕ) :
    (Group.powerGraph (DihedralGroup n)).IsCyclicallySeparable ↔
      (Group.powerGraph (Multiplicative (ZMod n))).IsCyclicallySeparable := by
  rw [(SimpleGraph.isCyclicallySeparable_induce_compl_iff_of_universal
      fun d hd v hv ↦ forall_adj_singleton_one d hd v hv.symm).symm,
    (SimpleGraph.isCyclicallySeparable_induce_compl_iff_of_universal
      fun d hd v hv ↦ forall_adj_singleton_one d hd v hv.symm).symm,
    ← (dihedralPowerGraphComplOneIso n).isCyclicallySeparable_iff,
    isCyclicallySeparable_sum_bot_iff]

/-- For every `n : ℕ`, the cyclic vertex connectivity of `Group.powerGraph (DihedralGroup n)`
coincides with that of `Group.powerGraph (Multiplicative (ZMod n))`. -/
theorem cyclicVertexConnectivity_powerGraph_dihedralGroup_eq_zmod (n : ℕ) :
    (Group.powerGraph (DihedralGroup n)).cyclicVertexConnectivity =
      (Group.powerGraph (Multiplicative (ZMod n))).cyclicVertexConnectivity := by
  rw [SimpleGraph.cyclicVertexConnectivity_eq_encard_add_induce_compl_dominating
      forall_adj_singleton_one,
    SimpleGraph.cyclicVertexConnectivity_eq_encard_add_induce_compl_dominating
      forall_adj_singleton_one,
    ← (dihedralPowerGraphComplOneIso n).cyclicVertexConnectivity_eq,
    cyclicVertexConnectivity_sum_bot, Set.encard_singleton, Set.encard_singleton]

/-- For every positive integer `n`, the power graph of `DihedralGroup n` is cyclically separable
if and only if `n` has at least two distinct prime factors, `n ≠ p₁ * p₂` for any primes
`p₁ < p₂` with `p₁ ≤ 3`, and `n ≠ 12`. -/
theorem isCyclicallySeparable_powerGraph_dihedralGroup_iff_of_pos {n : ℕ} (hn : 0 < n) :
    (Group.powerGraph (DihedralGroup n)).IsCyclicallySeparable ↔
      2 ≤ n.primeFactors.card ∧
      (∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime → p₁ < p₂ → p₁ ≤ 3 → n ≠ p₁ * p₂) ∧
      n ≠ 12 :=
  (isCyclicallySeparable_powerGraph_dihedralGroup_iff_zmod n).trans
    (isCyclicallySeparable_powerGraph_zmod_iff' hn)

/-- For every integer `n ≥ 3`, the power graph of `DihedralGroup n` is cyclically separable if and
only if `n` has at least two distinct prime factors, `n ≠ p₁ * p₂` for any primes `p₁ < p₂` with
`p₁ ≤ 3`, and `n ≠ 12`. -/
theorem isCyclicallySeparable_powerGraph_dihedralGroup_iff {n : ℕ} (hn : 3 ≤ n) :
    (Group.powerGraph (DihedralGroup n)).IsCyclicallySeparable ↔
      2 ≤ n.primeFactors.card ∧
      (∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime → p₁ < p₂ → p₁ ≤ 3 → n ≠ p₁ * p₂) ∧
      n ≠ 12 :=
  isCyclicallySeparable_powerGraph_dihedralGroup_iff_of_pos (by omega)

end DihedralReduction

/-! ### 3. Vertex Connectivity vs. Cyclic Vertex Connectivity for Dihedral Groups -/

section DihedralConnectivitySeparation

/-- For `n ≥ 2`, `{1}` is a vertex cutset of `Group.powerGraph (DihedralGroup n)`. -/
theorem isVertexCutset_powerGraph_dihedralGroup_singleton_one {n : ℕ} (hn : 2 ≤ n) :
    (Group.powerGraph (DihedralGroup n)).IsVertexCutset ({1} : Set (DihedralGroup n)) := by
  let S : Set (DihedralGroup n) := {1}
  refine (SimpleGraph.isVertexCutset_iff_exists_not_reachable _ _).mpr
    ⟨⟨DihedralGroup.sr 0, TauCeti.dihedralSr_ne_one 0⟩,
      ⟨DihedralGroup.sr 1, TauCeti.dihedralSr_ne_one 1⟩, ?_⟩
  rintro ⟨p⟩
  have hstay : ∀ {u v : (Sᶜ : Set (DihedralGroup n))},
      ((Group.powerGraph (DihedralGroup n)).induce Sᶜ).Walk u v →
        u.1 = DihedralGroup.sr 0 → v.1 = DihedralGroup.sr 0 := by
    intro u v q
    induction q with
    | nil => exact id
    | @cons a b c hab _ _ =>
      intro ha0
      have hadj : (Group.powerGraph (DihedralGroup n)).Adj (DihedralGroup.sr 0) b.1 := ha0 ▸ hab
      exact (b.2 (Group.eq_one_of_powerGraph_adj_of_isMaximalInvolution
        (dihedral_isMaximalInvolution_sr 0) hadj)).elim
  have : Fact (1 < n) := ⟨by omega⟩
  exact zero_ne_one (DihedralGroup.sr.inj (hstay p rfl)).symm

/-- For `n ≥ 2`, the power graph `Group.powerGraph (DihedralGroup n)` has vertex connectivity
`1`. -/
theorem vertexConnectivity_powerGraph_dihedralGroup {n : ℕ} (hn : 2 ≤ n) :
    (Group.powerGraph (DihedralGroup n)).vertexConnectivity = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using SimpleGraph.vertexConnectivity_le_encard_of_isVertexCutset
      (isVertexCutset_powerGraph_dihedralGroup_singleton_one hn)
  · have h1 : (Group.powerGraph (DihedralGroup n)).IsVertexConnected 1 :=
      SimpleGraph.isVertexConnected_one.mpr ⟨Group.connected_powerGraph _, inferInstance⟩
    exact_mod_cast (SimpleGraph.isVertexConnected_iff_le_vertexConnectivity 1).mp h1

private lemma not_isCyclicVertexCutset_powerGraph_dihedralGroup_singleton_one {n : ℕ}
    (hn : 2 ≤ n) :
    ¬ (Group.powerGraph (DihedralGroup n)).IsCyclicVertexCutset
      ({1} : Set (DihedralGroup n)) := by
  let S : Set (DihedralGroup n) := {1}
  let G' := (Group.powerGraph (DihedralGroup n)).induce Sᶜ
  have hr1 : DihedralGroup.r (1 : ZMod n) ∉ S := fun h ↦ by
    have hord := congrArg orderOf (Set.mem_singleton_iff.mp h)
    rw [DihedralGroup.orderOf_r_one, orderOf_one] at hord
    omega
  let v₀ : (Sᶜ : Set (DihedralGroup n)) := ⟨DihedralGroup.r 1, hr1⟩
  let U : Set (Sᶜ : Set (DihedralGroup n)) := {x | x.1 ∈ TauCeti.dihedralRotations n}
  refine SimpleGraph.not_isCyclicVertexCutset_of_at_most_one_cyclic_set (U := U) ?_ ?_
  · intro x hx y hy
    have hreach : ∀ z : (Sᶜ : Set (DihedralGroup n)),
        z.1 ∈ TauCeti.dihedralRotations n → G'.Reachable z v₀ := by
      intro z hz
      rcases eq_or_ne z v₀ with rfl | hne
      · exact .rfl
      · obtain ⟨i, hzi⟩ := TauCeti.mem_dihedralRotations_iff.mp hz
        have : NeZero n := ⟨by omega⟩
        have hpow : z.1 ∈ Subgroup.zpowers v₀.1 :=
          Subgroup.mem_zpowers_iff.mpr ⟨(i.val : ℤ), by
            change (DihedralGroup.r (1 : ZMod n)) ^ (i.val : ℤ) = z.1
            rw [zpow_natCast, DihedralGroup.r_one_pow, ZMod.natCast_zmod_val, ← hzi]⟩
        exact SimpleGraph.Adj.reachable (G := G')
          (Group.powerGraph_adj.mpr ⟨Subtype.coe_ne_coe.mpr hne, Or.inl hpow⟩)
    exact (hreach x hx).trans (hreach y hy).symm
  · intro x hx
    rcases hxg : x.1 with i | i
    · exact (hx (by
        change x.1 ∈ TauCeti.dihedralRotations n
        rw [hxg]
        exact TauCeti.r_mem_dihedralRotations i)).elim
    · apply SimpleGraph.not_exists_isCycle_of_encard_le_two
      have hsub : {w : (Sᶜ : Set (DihedralGroup n)) | G'.Reachable x w} ⊆ {x} := by
        rintro w ⟨p⟩
        cases p with
        | nil => rfl
        | @cons _ y _ hstep _ =>
          have hadj : (Group.powerGraph (DihedralGroup n)).Adj (DihedralGroup.sr i) y.1 :=
            hxg ▸ hstep
          exact (y.2 (Group.eq_one_of_powerGraph_adj_of_isMaximalInvolution
            (dihedral_isMaximalInvolution_sr i) hadj)).elim
      exact (Set.encard_le_encard hsub).trans (by rw [Set.encard_singleton]; norm_num)

/-- For every `n ≥ 1`, the vertex connectivity and cyclic vertex connectivity of
`Group.powerGraph (DihedralGroup n)` are distinct. -/
theorem vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_dihedralGroup_of_one_le
    {n : ℕ} (hn : 1 ≤ n) :
    (Group.powerGraph (DihedralGroup n)).vertexConnectivity ≠
      (Group.powerGraph (DihedralGroup n)).cyclicVertexConnectivity := by
  have : NeZero n := ⟨by omega⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine SimpleGraph.vertexConnectivity_ne_cyclicVertexConnectivity_of_not_isCyclicallySeparable
      fun hsep ↦ ?_
    have h6 := hsep.six_le_encard
    rw [ENat.card_eq_coe_fintype_card, DihedralGroup.card] at h6
    norm_num at h6
  · intro heq
    obtain ⟨S, hmin, hcyc⟩ :=
      (SimpleGraph.vertexConnectivity_eq_cyclicVertexConnectivity_iff
        (Group.powerGraph (DihedralGroup n))).mp heq
    have hcard : S.encard = 1 := by
      rw [hmin.encard_eq_vertexConnectivity, vertexConnectivity_powerGraph_dihedralGroup hn2]
    have h1 : 1 ∈ S :=
      SimpleGraph.mem_of_isCyclicVertexCutset_of_forall_adj
        (fun _ hv ↦ Group.powerGraph_adj_one_left.mpr hv) hcyc
    have hSeq : S = {1} := Set.ext fun x ↦
      ⟨fun hx ↦ Set.encard_le_one_iff.mp hcard.le x 1 hx h1,
       fun hx ↦ Set.mem_singleton_iff.mp hx ▸ h1⟩
    exact not_isCyclicVertexCutset_powerGraph_dihedralGroup_singleton_one hn2 (hSeq ▸ hcyc)

/-- For every `n ≥ 3`, the vertex connectivity and cyclic vertex connectivity of
`Group.powerGraph (DihedralGroup n)` are distinct. -/
theorem vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_dihedralGroup
    {n : ℕ} (hn : 3 ≤ n) :
    (Group.powerGraph (DihedralGroup n)).vertexConnectivity ≠
      (Group.powerGraph (DihedralGroup n)).cyclicVertexConnectivity :=
  vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_dihedralGroup_of_one_le (by omega)

end DihedralConnectivitySeparation

/-! ### 4. Concrete Intended-Domain Witness -/

section DihedralWitness

private lemma orderOf_dvd_of_mem_zpowers_group {G : Type*} [Group G] {u v : G}
    (h : u ∈ Subgroup.zpowers v) : orderOf u ∣ orderOf v := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  rw [← orderOf_pow_natAbs]
  exact orderOf_pow_dvd k.natAbs

/-- Intended-domain witness on `DihedralGroup 18` ($D_{36}$): the power graph is cyclically
separable while `vertexConnectivity = 1 ≠ cyclicVertexConnectivity`. -/
theorem isCyclicallySeparable_powerGraph_dihedralGroup_eighteen :
    (Group.powerGraph (DihedralGroup 18)).IsCyclicallySeparable ∧
      (Group.powerGraph (DihedralGroup 18)).vertexConnectivity = 1 ∧
      (Group.powerGraph (DihedralGroup 18)).vertexConnectivity ≠
        (Group.powerGraph (DihedralGroup 18)).cyclicVertexConnectivity := by
  refine ⟨?_, vertexConnectivity_powerGraph_dihedralGroup (by norm_num),
    vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_dihedralGroup (by norm_num)⟩
  let A : Set (DihedralGroup 18) := {DihedralGroup.r 2, DihedralGroup.r 4, DihedralGroup.r 8}
  let B : Set (DihedralGroup 18) := {DihedralGroup.r 9, DihedralGroup.r 3, DihedralGroup.r 15}
  refine ⟨(A ∪ B)ᶜ, SimpleGraph.isCyclicVertexCutset_compl_union_of_isClique
    (G := Group.powerGraph (DihedralGroup 18)) ?_ ?_ ?_ ?_ ?_⟩
  · have h24 : (Group.powerGraph (DihedralGroup 18)).Adj (.r 2) (.r 4) :=
      Group.powerGraph_adj.mpr ⟨by decide, Or.inr ⟨2, by decide⟩⟩
    have h28 : (Group.powerGraph (DihedralGroup 18)).Adj (.r 2) (.r 8) :=
      Group.powerGraph_adj.mpr ⟨by decide, Or.inr ⟨4, by decide⟩⟩
    have h48 : (Group.powerGraph (DihedralGroup 18)).Adj (.r 4) (.r 8) :=
      Group.powerGraph_adj.mpr ⟨by decide, Or.inr ⟨2, by decide⟩⟩
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hne
    exacts [(hne rfl).elim, h24, h28, h24.symm, (hne rfl).elim, h48, h28.symm, h48.symm,
      (hne rfl).elim]
  · have h93 : (Group.powerGraph (DihedralGroup 18)).Adj (.r 9) (.r 3) :=
      Group.powerGraph_adj.mpr ⟨by decide, Or.inl ⟨3, by decide⟩⟩
    have h915 : (Group.powerGraph (DihedralGroup 18)).Adj (.r 9) (.r 15) :=
      Group.powerGraph_adj.mpr ⟨by decide, Or.inl ⟨3, by decide⟩⟩
    have h315 : (Group.powerGraph (DihedralGroup 18)).Adj (.r 3) (.r 15) :=
      Group.powerGraph_adj.mpr ⟨by decide, Or.inr ⟨5, by decide⟩⟩
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hne
    exacts [(hne rfl).elim, h93, h915, h93.symm, (hne rfl).elim, h315, h915.symm, h315.symm,
      (hne rfl).elim]
  · rw [Set.encard_insert_of_notMem (by decide), Set.encard_pair (by decide)]; norm_num
  · rw [Set.encard_insert_of_notMem (by decide), Set.encard_pair (by decide)]; norm_num
  · intro x hx y hy hadj
    have hx_ord : orderOf x = 9 := by
      rcases hx with rfl | rfl | rfl <;> rw [DihedralGroup.orderOf_r] <;> decide
    have hy_ord : orderOf y = 2 ∨ orderOf y = 6 := by
      rcases hy with rfl | rfl | rfl
      exacts [Or.inl (by rw [DihedralGroup.orderOf_r]; decide),
        Or.inr (by rw [DihedralGroup.orderOf_r]; decide),
        Or.inr (by rw [DihedralGroup.orderOf_r]; decide)]
    rcases (Group.powerGraph_adj.mp hadj).2 with hxy | hyx
    · have hdvd : 9 ∣ orderOf y := hx_ord ▸ orderOf_dvd_of_mem_zpowers_group hxy
      rcases hy_ord with hy_eq | hy_eq <;> rw [hy_eq] at hdvd <;> norm_num at hdvd
    · have hdvd : orderOf y ∣ 9 := hx_ord ▸ orderOf_dvd_of_mem_zpowers_group hyx
      rcases hy_ord with hy_eq | hy_eq <;> rw [hy_eq] at hdvd <;> norm_num at hdvd

end DihedralWitness

end Papers.arxiv_2504_00571
