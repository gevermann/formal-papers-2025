module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zalán Molnár, "Notes on ultrafilter
   extensions of almost bounded structures", arXiv:2502.09451, https://arxiv.org/abs/2502.09451.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.UltrafilterExtension
public import Papers.arxiv_2502_09451.ElementaryExtensions

import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Order

/-!
# Valuation-Restricted Bisimulations from Pointed $\omega$-Neighborhood Isomorphisms

Auxiliary module supporting Theorem 2.12 (`thm:almost_modal`) and Corollary 2.13 (`cor`) of
Zalán Molnár, *"Notes on ultrafilter extensions of almost bounded structures"*
(`arXiv:2502.09451`): constructs a surjective finite-support valuation bisimulation
(`ModalFormula.frameLogic_subset_of_forall_valuation_bisimulation`) between two decomposed
structures $(W_1, S_1 \cup P_1, d_1)$ and $(W_2, S_2 \cup P_2, d_2)$ whenever every
non-constant $\omega$-component has matching `PointedPOmegaIso` partners and either at least
$2^{\aleph_0}$ disjoint isomorphic $S_1$-components or a bijection with isomorphic
$S_2$-components.
-/


@[expose] public section

namespace Papers.arxiv_2502_09451

universe u w

open Cardinal SetRel

section PointedPOmegaBisimulation

private def castPointedPOmegaIsoRight {W_a W_b IInf : Type u} {S_a P_a : SetRel W_a W_a}
    {d_a : IInf → W_a} {S_b P_b : SetRel W_b W_b} {d_b : IInf → W_b} {x_a : W_a} {x_b x_b' : W_b}
    (h : x_b = x_b') (f : PointedPOmegaIso S_a P_a d_a S_b P_b d_b x_a x_b) :
    PointedPOmegaIso S_a P_a d_a S_b P_b d_b x_a x_b' :=
  h ▸ f

private lemma castPointedPOmegaIsoRight_apply {W_a W_b IInf : Type u} {S_a P_a : SetRel W_a W_a}
    {d_a : IInf → W_a} {S_b P_b : SetRel W_b W_b} {d_b : IInf → W_b} {x_a : W_a} {x_b x_b' : W_b}
    (h : x_b = x_b') (f : PointedPOmegaIso S_a P_a d_a S_b P_b d_b x_a x_b)
    (z : reachOmega S_a x_a) :
    ((castPointedPOmegaIsoRight h f).toOmegaIso z : W_b) = (f.toOmegaIso z : W_b) := by
  subst h; rfl

private noncomputable def rerootPointedPOmegaIso {W_a W_b : Type u} {IInf : Type u}
    {S_a P_a : SetRel W_a W_a} {d_a : IInf → W_a}
    {S_b P_b : SetRel W_b W_b} {d_b : IInf → W_b} {x_a : W_a} {x_b : W_b}
    (f : PointedPOmegaIso S_a P_a d_a S_b P_b d_b x_a x_b) (y_a : reachOmega S_a x_a) :
    PointedPOmegaIso S_a P_a d_a S_b P_b d_b y_a.1 (f.toOmegaIso y_a).1 :=
  let y_b := f.toOmegaIso y_a
  have heq_a : reachOmega S_a y_a.1 = reachOmega S_a x_a := reachOmega_eq_of_mem S_a y_a.2
  have heq_b : reachOmega S_b y_b.1 = reachOmega S_b x_b := reachOmega_eq_of_mem S_b y_b.2
  let e_a : reachOmega S_a y_a.1 ≃ reachOmega S_a x_a :=
    Equiv.mk (fun z ↦ ⟨z.1, heq_a.subset z.2⟩) (fun z ↦ ⟨z.1, heq_a.symm.subset z.2⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  let e_b : reachOmega S_b x_b ≃ reachOmega S_b y_b.1 :=
    Equiv.mk (fun z ↦ ⟨z.1, heq_b.symm.subset z.2⟩) (fun z ↦ ⟨z.1, heq_b.subset z.2⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  { toOmegaIso :=
      { toEquiv := e_a.trans (f.toOmegaIso.toEquiv.trans e_b)
        map_root := Subtype.ext (by
          dsimp only [e_a, e_b, Equiv.trans_apply]
          have hsub : (⟨y_a.1, heq_a.subset (mem_reachOmega_self S_a y_a.1)⟩ :
              reachOmega S_a x_a) = y_a := Subtype.ext rfl
          exact congrArg Subtype.val (congrArg f.toOmegaIso.toEquiv hsub))
        map_rel_iff' := fun z₁ z₂ ↦
          f.map_rel_iff ⟨z₁.1, heq_a.subset z₁.2⟩ ⟨z₂.1, heq_a.subset z₂.2⟩ }
    map_left_rel_iff' := fun z t ↦ f.map_left_rel_iff ⟨z.1, heq_a.subset z.2⟩ t
    map_right_rel_iff' := fun t z ↦ f.map_right_rel_iff t ⟨z.1, heq_a.subset z.2⟩ }

private lemma rerootPointedPOmegaIso_apply {W_a W_b : Type u} {IInf : Type u}
    {S_a P_a : SetRel W_a W_a} {d_a : IInf → W_a}
    {S_b P_b : SetRel W_b W_b} {d_b : IInf → W_b} {x_a : W_a} {x_b : W_b}
    (f : PointedPOmegaIso S_a P_a d_a S_b P_b d_b x_a x_b) (y_a : reachOmega S_a x_a)
    (z : reachOmega S_a y_a.1) :
    ((rerootPointedPOmegaIso f y_a).toOmegaIso z : W_b) =
      (f.toOmegaIso ⟨z.1, (reachOmega_eq_of_mem S_a y_a.2).subset z.2⟩ : W_b) := by
  dsimp only [rerootPointedPOmegaIso, PointedPOmegaIso.toOmegaIso, Equiv.trans_apply]
  rfl

/-- If two decomposed frames $(W_1, S_1 \cup P_1, d_1)$ and $(W_2, S_2 \cup P_2, d_2)$ have
isomorphic $P$-traces on constants, matching `PointedPOmegaIso` representatives for all
non-constant $\omega$-components, and either $\ge 2^{\aleph_0}$ disjoint isomorphic
$S_1$-components or a bijection with isomorphic $S_2$-components in each class, then
$\Lambda(S_1 \cup P_1) \subseteq \Lambda(S_2 \cup P_2)$. -/
theorem frameLogic_subset_of_pOmegaSystem
    {W₁ W₂ IInf : Type u} {S₁ P₁ : SetRel W₁ W₁} {d₁ : IInf → W₁}
    {S₂ P₂ : SetRel W₂ W₂} {d₂ : IInf → W₂} {bd₁ bd₂ : ℕ}
    (hS₁ : IsBoundedWith S₁ bd₁) (_hS₂ : IsBoundedWith S₂ bd₂)
    (hd₁_inj : Function.Injective d₁) (_hd₂_inj : Function.Injective d₂)
    (hd₁_iso : ∀ (t : IInf) (x : W₁), (d₁ t, x) ∉ S₁ ∧ (x, d₁ t) ∉ S₁)
    (hd₂_iso : ∀ (t : IInf) (x : W₂), (d₂ t, x) ∉ S₂ ∧ (x, d₂ t) ∉ S₂)
    (hP₁_end : ∀ x y : W₁, (x, y) ∈ P₁ → (∃ t : IInf, x = d₁ t) ∨ (∃ t : IInf, y = d₁ t))
    (hP₂_end : ∀ x y : W₂, (x, y) ∈ P₂ → (∃ t : IInf, x = d₂ t) ∨ (∃ t : IInf, y = d₂ t))
    (hP_const : ∀ t₁ t₂ : IInf, (d₁ t₁, d₁ t₂) ∈ P₁ ↔ (d₂ t₁, d₂ t₂) ∈ P₂)
    (hex_2_of_1 : ∀ x₁ : W₁, (∀ t : IInf, x₁ ≠ d₁ t) →
      ∃ x₂ : W₂, (∀ t : IInf, x₂ ≠ d₂ t) ∧
        Nonempty (PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ x₁ x₂))
    (hex_1_of_2 : ∀ x₂ : W₂, (∀ t : IInf, x₂ ≠ d₂ t) →
      ∃ x₁ : W₁, (∀ t : IInf, x₁ ≠ d₁ t) ∧
        Nonempty (PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ x₁ x₂))
    (habund : ∀ x₁ : W₁, (∀ t : IInf, x₁ ≠ d₁ t) →
      ((2 : Cardinal.{u}) ^ ℵ₀ ≤
        #{C₁ : Set W₁ | ∃ y₁ : W₁, (∀ t : IInf, y₁ ≠ d₁ t) ∧
          Nonempty (PointedPOmegaIso S₁ P₁ d₁ S₁ P₁ d₁ x₁ y₁) ∧ reachOmega S₁ y₁ = C₁}) ∨
      Nonempty
        ({C₁ : Set W₁ | ∃ y₁ : W₁, (∀ t : IInf, y₁ ≠ d₁ t) ∧
          Nonempty (PointedPOmegaIso S₁ P₁ d₁ S₁ P₁ d₁ x₁ y₁) ∧ reachOmega S₁ y₁ = C₁} ≃
         {C₂ : Set W₂ | ∃ y₂ : W₂, (∀ t : IInf, y₂ ≠ d₂ t) ∧
          Nonempty (PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ x₁ y₂) ∧ reachOmega S₂ y₂ = C₂}))
    (K : Type w) :
    ModalFormula.frameLogic K (S₁ ∪ P₁) ⊆ ModalFormula.frameLogic K (S₂ ∪ P₂) := by
  classical
  refine ModalFormula.frameLogic_subset_of_forall_valuation_bisimulation fun S_vars hS_fin V₂ ↦ ?_
  let NonConst₁ := {x : W₁ // ∀ t : IInf, x ≠ d₁ t}
  let isoSetoid : Setoid NonConst₁ :=
    { r := fun x y ↦ Nonempty (PointedPOmegaIso S₁ P₁ d₁ S₁ P₁ d₁ x.1 y.1)
      iseqv :=
        { refl := fun x ↦ ⟨PointedPOmegaIso.refl S₁ P₁ d₁ x.1⟩
          symm := fun ⟨f⟩ ↦ ⟨f.symm⟩
          trans := fun ⟨f⟩ ⟨g⟩ ↦ ⟨f.trans g⟩ } }
  let Class₁ := Quotient isoSetoid
  let rep₁ : Class₁ → NonConst₁ := Quotient.out
  let classOf (x : NonConst₁) : Class₁ := Quotient.mk isoSetoid x
  have hrep_iso : ∀ x : NonConst₁,
      Nonempty (PointedPOmegaIso S₁ P₁ d₁ S₁ P₁ d₁ (rep₁ (classOf x)).1 x.1) :=
    fun x ↦ Quotient.exact' (Quotient.out_eq (classOf x))
  let Comp₁ (c : Class₁) := {C₁ : Set W₁ | ∃ y₁ : NonConst₁,
    Nonempty (PointedPOmegaIso S₁ P₁ d₁ S₁ P₁ d₁ (rep₁ c).1 y₁.1) ∧ reachOmega S₁ y₁.1 = C₁}
  let Comp₂ (c : Class₁) := {C₂ : Set W₂ | ∃ y₂ : W₂, (∀ t : IInf, y₂ ≠ d₂ t) ∧
    Nonempty (PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ (rep₁ c).1 y₂) ∧ reachOmega S₂ y₂ = C₂}
  have hComp₂_ne : ∀ c : Class₁, Nonempty (Comp₂ c) := fun c ↦ by
    obtain ⟨b, hb_ne, hη⟩ := hex_2_of_1 (rep₁ c).1 (rep₁ c).2
    exact ⟨⟨reachOmega S₂ b, b, hb_ne, hη, rfl⟩⟩
  let root₂ (c : Class₁) (C₂ : Comp₂ c) : W₂ := Classical.choose C₂.2
  have hroot₂_spec : ∀ (c : Class₁) (C₂ : Comp₂ c),
      (∀ t : IInf, root₂ c C₂ ≠ d₂ t) ∧
        Nonempty (PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ (rep₁ c).1 (root₂ c C₂)) ∧
        reachOmega S₂ (root₂ c C₂) = C₂.1 :=
    fun c C₂ ↦ Classical.choose_spec C₂.2
  let iso₂ (c : Class₁) (C₂ : Comp₂ c) :
      PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ (rep₁ c).1 (root₂ c C₂) :=
    Classical.choice (hroot₂_spec c C₂).2.1
  let _ : Finite S_vars := hS_fin.to_subtype
  let colOf (c : Class₁) (C₂ : Comp₂ c) : reachOmega S₁ (rep₁ c).1 → (S_vars → Bool) :=
    fun z k ↦ decide (((iso₂ c C₂).toOmegaIso z : W₂) ∈ V₂ k.1)
  let Component₁ := {S : Set W₁ | ∃ x : NonConst₁, reachOmega S₁ x.1 = S}
  let base₁_raw (Ω : Component₁) : NonConst₁ := Classical.choose Ω.2
  have hbase₁_raw (Ω : Component₁) : reachOmega S₁ (base₁_raw Ω).1 = Ω.1 :=
    Classical.choose_spec Ω.2
  let Fiber₁_raw (c : Class₁) := {Ω : Component₁ | classOf (base₁_raw Ω) = c}
  let TrueBigClass : Set Class₁ :=
    {c : Class₁ | (2 : Cardinal.{max u w}) ^ ℵ₀ ≤ Cardinal.lift.{max u w, u} #(Fiber₁_raw c)}
  let base₁ (Ω : Component₁) : NonConst₁ :=
    if classOf (base₁_raw Ω) ∈ TrueBigClass then base₁_raw Ω
    else if h : ∃ y₁ : NonConst₁, y₁.1 ∈ Ω.1 ∧ classOf y₁ ∈ TrueBigClass then
      Classical.choose h
    else
      let S_cl : Set Class₁ := {c : Class₁ | ∃ y₁ : NonConst₁, y₁.1 ∈ Ω.1 ∧ classOf y₁ = c}
      have hS_ne : S_cl.Nonempty :=
        ⟨classOf (base₁_raw Ω), base₁_raw Ω,
          by rw [← hbase₁_raw Ω]; exact mem_reachOmega_self S₁ _, rfl⟩
      let wf : WellFounded (WellOrderingRel : Class₁ → Class₁ → Prop) :=
        WellOrderingRel.isWellOrder.wf
      let c_min : Class₁ := WellFounded.min wf S_cl hS_ne
      have hc_min : c_min ∈ S_cl := WellFounded.min_mem wf S_cl hS_ne
      Classical.choose hc_min
  have hbase₁_spec (Ω : Component₁) : reachOmega S₁ (base₁ Ω).1 = Ω.1 := by
    dsimp only [base₁]
    split_ifs with h1 h2
    · exact hbase₁_raw Ω
    · have hmem : (Classical.choose h2).1 ∈ reachOmega S₁ (base₁_raw Ω).1 := by
        rw [hbase₁_raw Ω]; exact (Classical.choose_spec h2).1
      rw [reachOmega_eq_of_mem S₁ hmem, hbase₁_raw Ω]
    · let S_cl : Set Class₁ := {c : Class₁ | ∃ y₁ : NonConst₁, y₁.1 ∈ Ω.1 ∧ classOf y₁ = c}
      have hS_ne : S_cl.Nonempty :=
        ⟨classOf (base₁_raw Ω), base₁_raw Ω,
          by rw [← hbase₁_raw Ω]; exact mem_reachOmega_self S₁ _, rfl⟩
      let wf : WellFounded (WellOrderingRel : Class₁ → Class₁ → Prop) :=
        WellOrderingRel.isWellOrder.wf
      have hc_min : WellFounded.min wf S_cl hS_ne ∈ S_cl :=
        WellFounded.min_mem wf S_cl hS_ne
      have hmem : (Classical.choose hc_min).1 ∈ reachOmega S₁ (base₁_raw Ω).1 := by
        rw [hbase₁_raw Ω]; exact (Classical.choose_spec hc_min).1
      rw [reachOmega_eq_of_mem S₁ hmem, hbase₁_raw Ω]
  have hbase₁_big (Ω : Component₁) (y₁ : NonConst₁) (hy₁_mem : y₁.1 ∈ Ω.1)
      (hy₁_big : classOf y₁ ∈ TrueBigClass) : classOf (base₁ Ω) ∈ TrueBigClass := by
    dsimp only [base₁]
    split_ifs with h1 h2
    · exact h1
    · exact (Classical.choose_spec h2).2
    · exact False.elim (h2 ⟨y₁, hy₁_mem, hy₁_big⟩)
  have hbase₁_min (Ω : Component₁)
      (hno_big : ¬ ∃ y₁ : NonConst₁, y₁.1 ∈ Ω.1 ∧ classOf y₁ ∈ TrueBigClass)
      (y₁ : NonConst₁) (hy₁_mem : y₁.1 ∈ Ω.1) :
      classOf (base₁ Ω) = classOf y₁ ∨ WellOrderingRel (classOf (base₁ Ω)) (classOf y₁) := by
    have hraw_not_big : classOf (base₁_raw Ω) ∉ TrueBigClass := fun hb ↦
      hno_big ⟨base₁_raw Ω, by rw [← hbase₁_raw Ω]; exact mem_reachOmega_self S₁ _, hb⟩
    let S_cl : Set Class₁ := {c : Class₁ | ∃ z₁ : NonConst₁, z₁.1 ∈ Ω.1 ∧ classOf z₁ = c}
    have hS_ne : S_cl.Nonempty :=
      ⟨classOf (base₁_raw Ω), base₁_raw Ω,
        by rw [← hbase₁_raw Ω]; exact mem_reachOmega_self S₁ _, rfl⟩
    let wf : WellFounded (WellOrderingRel : Class₁ → Class₁ → Prop) :=
      WellOrderingRel.isWellOrder.wf
    let c_min : Class₁ := WellFounded.min wf S_cl hS_ne
    have hc_min : c_min ∈ S_cl := WellFounded.min_mem wf S_cl hS_ne
    have hbase_eq : classOf (base₁ Ω) = c_min := by
      have hb_def : base₁ Ω = Classical.choose hc_min := by
        dsimp only [base₁]
        simp only [hraw_not_big, hno_big, ↓reduceIte, ↓reduceDIte]
      rw [hb_def]
      exact (Classical.choose_spec hc_min).2
    rw [hbase_eq]
    have hnot_lt : ¬ WellOrderingRel (classOf y₁) c_min :=
      WellFounded.not_lt_min wf S_cl (x := classOf y₁) ⟨y₁, hy₁_mem, rfl⟩
    rcases trichotomous_of (WellOrderingRel : Class₁ → Class₁ → Prop) (classOf y₁) c_min with
      hlt | heq | hgt
    · exact False.elim (hnot_lt hlt)
    · exact Or.inl heq.symm
    · exact Or.inr hgt
  let Fiber₁ (c : Class₁) := {Ω : Component₁ | classOf (base₁ Ω) = c}
  let isoOfFiber (c : Class₁) (Ωf : Fiber₁ c) :
      PointedPOmegaIso S₁ P₁ d₁ S₁ P₁ d₁ (rep₁ c).1 (base₁ Ωf.1).1 := by
    obtain ⟨Ω, rfl⟩ := Ωf
    exact (hrep_iso (base₁ Ω)).some
  have hfiber₁_big (c : Class₁) (hc : c ∈ TrueBigClass) :
      (2 : Cardinal.{max u w}) ^ ℵ₀ ≤ Cardinal.lift.{max u w, u} #(Fiber₁ c) := by
    have hinj : Function.Injective
        (fun Ω : Fiber₁_raw c ↦ (⟨Ω.1, by
          change classOf (base₁ Ω.1) = c
          have hraw : classOf (base₁_raw Ω.1) = c := Ω.2
          dsimp only [base₁]
          simp only [hraw.symm ▸ hc, ↓reduceIte]
          exact hraw⟩ : Fiber₁ c)) :=
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Fiber₁ c → Component₁) h)
    exact hc.trans (Cardinal.lift_le.{max u w, u}.mpr (Cardinal.mk_le_of_injective hinj))
  have hex_habund (c : Class₁) :
      ((2 : Cardinal.{max u w}) ^ ℵ₀ ≤ Cardinal.lift.{max u w, u} #(Comp₁ c)) ∨
      Nonempty (Comp₁ c ≃ Comp₂ c) := by
    rcases habund (rep₁ c).1 (rep₁ c).2 with hbig | hbij_ne
    · left
      have hcomp_eq : #{C₁ : Set W₁ | ∃ y₁ : W₁, (∀ t : IInf, y₁ ≠ d₁ t) ∧
          Nonempty (PointedPOmegaIso S₁ P₁ d₁ S₁ P₁ d₁ (rep₁ c).1 y₁) ∧
          reachOmega S₁ y₁ = C₁} = #(Comp₁ c) :=
        Cardinal.mk_congr (Equiv.mk
          (fun C ↦ ⟨C.1, let ⟨y, hy, h⟩ := C.2; ⟨⟨y, hy⟩, h⟩⟩)
          (fun C ↦ ⟨C.1, let ⟨y, h⟩ := C.2; ⟨y.1, y.2, h⟩⟩)
          (fun _ ↦ rfl) (fun _ ↦ rfl))
      rw [← hcomp_eq]
      simpa using Cardinal.lift_le.{max u w, u}.mpr hbig
    · right
      obtain ⟨e_bij⟩ := hbij_ne
      have heq_set :
          {C₁ : Set W₁ | ∃ y₁ : W₁, (∀ t : IInf, y₁ ≠ d₁ t) ∧
            Nonempty (PointedPOmegaIso S₁ P₁ d₁ S₁ P₁ d₁ (rep₁ c).1 y₁) ∧
            reachOmega S₁ y₁ = C₁} =
          {C₁ : Set W₁ | ∃ y₁ : NonConst₁,
            Nonempty (PointedPOmegaIso S₁ P₁ d₁ S₁ P₁ d₁ (rep₁ c).1 y₁.1) ∧
            reachOmega S₁ y₁.1 = C₁} := by
        ext C; exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨⟨y, hy⟩, h⟩, fun ⟨y, h⟩ ↦ ⟨y.1, y.2, h⟩⟩
      let e_comp : Comp₁ c ≃
          {C₁ : Set W₁ | ∃ y₁ : W₁, (∀ t : IInf, y₁ ≠ d₁ t) ∧
            Nonempty (PointedPOmegaIso S₁ P₁ d₁ S₁ P₁ d₁ (rep₁ c).1 y₁) ∧
            reachOmega S₁ y₁ = C₁} :=
        Equiv.mk (fun C ↦ ⟨C.1, by dsimp only [Comp₁] at C; rw [heq_set]; exact C.2⟩)
          (fun C ↦ ⟨C.1, by dsimp only [Comp₁]; rw [← heq_set]; exact C.2⟩)
          (fun _ ↦ rfl) (fun _ ↦ rfl)
      exact ⟨e_comp.trans e_bij⟩
  have hex_matchFiber : ∀ c : Class₁, ∃ m : Fiber₁ c → Comp₂ c,
      (∀ (hc : c ∈ TrueBigClass) (C₂ : Comp₂ c),
        ∃ Ω : Fiber₁ c, colOf c (m Ω) = colOf c C₂) ∧
      (∀ (hc : c ∉ TrueBigClass) (hbij : Nonempty (Comp₁ c ≃ Comp₂ c)) (Ω : Fiber₁ c),
        m Ω = (Classical.choice hbij) ⟨Ω.1.1, base₁ Ω.1,
          ⟨isoOfFiber c Ω⟩, hbase₁_spec Ω.1⟩) := by
    intro c
    by_cases hc : c ∈ TrueBigClass
    · have _ : Countable (reachOmega S₁ (rep₁ c).1) :=
        (hS₁.countable_reachOmega (rep₁ c).1).to_subtype
      have hrange_le : Cardinal.lift.{u, max u w} #(Set.range (colOf c)) ≤
          Cardinal.lift.{max u w, u} #(Fiber₁ c) := by
        have hr1 : #(Set.range (colOf c)) ≤
            #(reachOmega S₁ (rep₁ c).1 → (S_vars → Bool)) :=
          Cardinal.mk_subtype_le (fun f ↦ f ∈ Set.range (colOf c))
        have hr1' : Cardinal.lift.{u, max u w} #(Set.range (colOf c)) ≤
            Cardinal.lift.{u, max u w} #(reachOmega S₁ (rep₁ c).1 → (S_vars → Bool)) :=
          Cardinal.lift_le.{u, max u w}.mpr hr1
        have hr_fn : Cardinal.lift.{u, max u w} #(reachOmega S₁ (rep₁ c).1 → (S_vars → Bool)) ≤
            (2 : Cardinal.{max u w}) ^ ℵ₀ := by
          rw [Cardinal.mk_arrow, Cardinal.lift_power]
          have hfin_le : Cardinal.lift.{u, max u w} (Cardinal.lift.{u, w} #(S_vars → Bool)) ≤
              (2 : Cardinal.{max u w}) ^ ℵ₀ := by
            have h1 : Cardinal.lift.{u, max u w} (Cardinal.lift.{u, w} #(S_vars → Bool)) ≤ ℵ₀ := by
              simpa using Cardinal.lift_le.{u, max u w}.mpr
                (Cardinal.lift_le.{u, w}.mpr
                  (le_of_lt (Cardinal.lt_aleph0_of_finite (S_vars → Bool))))
            exact h1.trans (le_of_lt (Cardinal.cantor ℵ₀))
          have hdom_le : Cardinal.lift.{u, max u w}
              (Cardinal.lift.{w, u} #(reachOmega S₁ (rep₁ c).1)) ≤ ℵ₀ := by
            simp [Cardinal.mk_le_aleph0]
          calc (Cardinal.lift.{u, max u w} (Cardinal.lift.{u, w} #(S_vars → Bool))) ^
                  (Cardinal.lift.{u, max u w}
                    (Cardinal.lift.{w, u} #(reachOmega S₁ (rep₁ c).1)))
              ≤ ((2 : Cardinal.{max u w}) ^ ℵ₀) ^
                  (Cardinal.lift.{u, max u w}
                    (Cardinal.lift.{w, u} #(reachOmega S₁ (rep₁ c).1))) :=
                Cardinal.power_le_power_right hfin_le
            _ ≤ ((2 : Cardinal.{max u w}) ^ ℵ₀) ^ ℵ₀ :=
                Cardinal.power_le_power_left (Cardinal.power_ne_zero ℵ₀ two_ne_zero) hdom_le
            _ = (2 : Cardinal.{max u w}) ^ (ℵ₀ * ℵ₀) := Cardinal.power_mul.symm
            _ = (2 : Cardinal.{max u w}) ^ ℵ₀ := by rw [Cardinal.aleph0_mul_aleph0]
        exact hr1'.trans (hr_fn.trans (hfiber₁_big c hc))
      obtain ⟨emb⟩ := Cardinal.lift_mk_le'.mp hrange_le
      have _ : Nonempty (Set.range (colOf c)) :=
        let ⟨C₂₀⟩ := hComp₂_ne c; ⟨⟨colOf c C₂₀, C₂₀, rfl⟩⟩
      let g : Fiber₁ c → Set.range (colOf c) := Function.invFun emb
      have hg_surj : Function.Surjective g := Function.invFun_surjective emb.injective
      let pick₂ : Set.range (colOf c) → Comp₂ c := fun r ↦ Classical.choose r.2
      refine ⟨fun Ω ↦ pick₂ (g Ω), ⟨fun _ C₂ ↦ ?_, fun hnot _ _ ↦ False.elim (hnot hc)⟩⟩
      obtain ⟨Ω, hΩ⟩ := hg_surj ⟨colOf c C₂, C₂, rfl⟩
      refine ⟨Ω, ?_⟩
      dsimp only
      rw [hΩ]
      exact Classical.choose_spec (⟨C₂, rfl⟩ : colOf c C₂ ∈ Set.range (colOf c))
    · by_cases hbij : Nonempty (Comp₁ c ≃ Comp₂ c)
      · refine ⟨fun Ω ↦ (Classical.choice hbij) ⟨Ω.1.1, base₁ Ω.1,
            ⟨isoOfFiber c Ω⟩, hbase₁_spec Ω.1⟩,
          ⟨fun h ↦ False.elim (hc h), fun _ _ _ ↦ rfl⟩⟩
      · exact ⟨fun _ ↦ Classical.choice (hComp₂_ne c),
          ⟨fun h ↦ False.elim (hc h), fun _ hb _ ↦ False.elim (hbij hb)⟩⟩
  let matchFiber : ∀ c : Class₁, Fiber₁ c → Comp₂ c := fun c ↦ Classical.choose (hex_matchFiber c)
  have hmatchFiber_big : ∀ (c : Class₁) (hc : c ∈ TrueBigClass) (C₂ : Comp₂ c),
      ∃ Ω : Fiber₁ c, colOf c (matchFiber c Ω) = colOf c C₂ :=
    fun c ↦ (Classical.choose_spec (hex_matchFiber c)).1
  have hmatchFiber_bij : ∀ (c : Class₁) (hc : c ∉ TrueBigClass)
      (hbij : Nonempty (Comp₁ c ≃ Comp₂ c)) (Ω : Fiber₁ c),
      matchFiber c Ω = (Classical.choice hbij) ⟨Ω.1.1, base₁ Ω.1,
        ⟨isoOfFiber c Ω⟩, hbase₁_spec Ω.1⟩ :=
    fun c ↦ (Classical.choose_spec (hex_matchFiber c)).2
  have hz_nonconst : ∀ (x : NonConst₁) (z : reachOmega S₁ x.1) (t : IInf), z.1 ≠ d₁ t := by
    intro x z t heq
    exact notMem_reachOmega_of_isolated (x.2 t) (hd₁_iso t) (Set.mem_of_eq_of_mem heq.symm z.2)
  let compOf (x : NonConst₁) : Component₁ := ⟨reachOmega S₁ x.1, x, rfl⟩
  let mapTo₂ (x : NonConst₁) (z : reachOmega S₁ x.1) : W₂ :=
    let Ω := compOf x
    let c := classOf (base₁ Ω)
    let Ωf : Fiber₁ c := ⟨Ω, rfl⟩
    have hz_base : z.1 ∈ reachOmega S₁ (base₁ Ω).1 := by
      rw [hbase₁_spec Ω]; exact z.2
    let z_rep := (isoOfFiber c Ωf).symm.toOmegaIso ⟨z.1, hz_base⟩
    ((iso₂ c (matchFiber c Ωf)).toOmegaIso z_rep : W₂)
  have hmapTo₂_congr : ∀ (x₁ x₂ : NonConst₁) (hΩ : compOf x₁ = compOf x₂)
      (w₁ : reachOmega S₁ x₁.1) (w₂ : reachOmega S₁ x₂.1) (hw : w₁.1 = w₂.1),
      mapTo₂ x₁ w₁ = mapTo₂ x₂ w₂ := by
    intro x₁ x₂ hΩ w₁ w₂ hw
    have hgen : ∀ (Ω_a Ω_b : Component₁) (hΩ' : Ω_a = Ω_b)
        (z_a : reachOmega S₁ (base₁ Ω_a).1) (z_b : reachOmega S₁ (base₁ Ω_b).1)
        (hz' : z_a.1 = z_b.1),
        ((iso₂ (classOf (base₁ Ω_a)) (matchFiber (classOf (base₁ Ω_a)) ⟨Ω_a, rfl⟩)).toOmegaIso
          ((isoOfFiber (classOf (base₁ Ω_a)) ⟨Ω_a, rfl⟩).symm.toOmegaIso z_a) : W₂) =
        ((iso₂ (classOf (base₁ Ω_b)) (matchFiber (classOf (base₁ Ω_b)) ⟨Ω_b, rfl⟩)).toOmegaIso
          ((isoOfFiber (classOf (base₁ Ω_b)) ⟨Ω_b, rfl⟩).symm.toOmegaIso z_b) : W₂) := by
      intro Ω_a Ω_b hΩ' z_a z_b hz'
      subst hΩ'
      have hz_eq : z_a = z_b := Subtype.ext hz'
      subst hz_eq
      rfl
    exact hgen (compOf x₁) (compOf x₂) hΩ
      ⟨w₁.1, by rw [hbase₁_spec (compOf x₁)]; exact w₁.2⟩
      ⟨w₂.1, by rw [hbase₁_spec (compOf x₂)]; exact w₂.2⟩ hw
  let V₁ : K → Set W₁ := fun k ↦ {x : W₁ |
    if hx : ∃ t : IInf, x = d₁ t then
      d₂ (Classical.choose hx) ∈ V₂ k
    else
      have hx_nc : ∀ t : IInf, x ≠ d₁ t := fun t heq ↦ hx ⟨t, heq⟩
      mapTo₂ ⟨x, hx_nc⟩ ⟨x, mem_reachOmega_self S₁ x⟩ ∈ V₂ k}
  let Z : W₁ → W₂ → Prop := fun w₁ w₂ ↦
    (∃ t : IInf, w₁ = d₁ t ∧ w₂ = d₂ t) ∨
    (∃ (hx₁ : ∀ t : IInf, w₁ ≠ d₁ t)
       (hx₂ : ∀ t : IInf, w₂ ≠ d₂ t)
       (f : PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ w₁ w₂),
      ∀ (z₁ : reachOmega S₁ w₁) (k : S_vars),
        z₁.1 ∈ V₁ k.1 ↔ (f.toOmegaIso z₁ : W₂) ∈ V₂ k.1)
  have hmapTo₂_inv : ∀ (x : NonConst₁) (z : reachOmega S₁ x.1),
      ∃ g : PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ z.1 (mapTo₂ x z),
        ∀ w : reachOmega S₁ z.1,
          (g.toOmegaIso w : W₂) = mapTo₂ x ⟨w.1, (reachOmega_eq_of_mem S₁ z.2).subset w.2⟩ := by
    intro x z
    let Ω := compOf x
    let c := classOf (base₁ Ω)
    let Ωf : Fiber₁ c := ⟨Ω, rfl⟩
    have hz_base : z.1 ∈ reachOmega S₁ (base₁ Ω).1 := by
      rw [hbase₁_spec Ω]; exact z.2
    let f_full : PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ (base₁ Ω).1
        (root₂ c (matchFiber c Ωf)) :=
      (isoOfFiber c Ωf).symm.trans (iso₂ c (matchFiber c Ωf))
    refine ⟨rerootPointedPOmegaIso f_full ⟨z.1, hz_base⟩, fun w ↦ ?_⟩
    exact rerootPointedPOmegaIso_apply f_full ⟨z.1, hz_base⟩ w
  have hV₁_nonconst : ∀ (x : NonConst₁) (k : K),
      x.1 ∈ V₁ k ↔ mapTo₂ x ⟨x.1, mem_reachOmega_self S₁ x.1⟩ ∈ V₂ k := by
    intro x k
    have hnot : ¬ ∃ t : IInf, x.1 = d₁ t := fun ⟨t, ht⟩ ↦ x.2 t ht
    change (if hx : ∃ t : IInf, x.1 = d₁ t then _ else _) ↔ _
    simp only [hnot, ↓reduceDIte]
    exact Iff.rfl
  have hV₁_const : ∀ (t : IInf) (k : K), d₁ t ∈ V₁ k ↔ d₂ t ∈ V₂ k := by
    intro t k
    have hex : ∃ t' : IInf, d₁ t = d₁ t' := ⟨t, rfl⟩
    change (if hx : ∃ t' : IInf, d₁ t = d₁ t' then _ else _) ↔ _
    simp only [hex, ↓reduceDIte, hd₁_inj (Classical.choose_spec hex).symm]
  have hmem_Z_mapTo₂ : ∀ x : NonConst₁,
      Z x.1 (mapTo₂ x ⟨x.1, mem_reachOmega_self S₁ x.1⟩) := by
    intro x
    dsimp only [Z]
    right
    let y₂ := mapTo₂ x ⟨x.1, mem_reachOmega_self S₁ x.1⟩
    let Ω := compOf x
    let c := classOf (base₁ Ω)
    let Ωf : Fiber₁ c := ⟨Ω, rfl⟩
    let C₂ := matchFiber c Ωf
    have hy₂_in_C₂ : y₂ ∈ C₂.1 := by
      rw [← (hroot₂_spec c C₂).2.2]
      exact ((iso₂ c C₂).toOmegaIso _).2
    have hy₂_nc : ∀ t : IInf, y₂ ≠ d₂ t := by
      intro t heq
      have hmem : d₂ t ∈ reachOmega S₂ (root₂ c C₂) := by
        rw [(hroot₂_spec c C₂).2.2, ← heq]; exact hy₂_in_C₂
      exact notMem_reachOmega_of_isolated ((hroot₂_spec c C₂).1 t) (hd₂_iso t) hmem
    obtain ⟨g, hg⟩ := hmapTo₂_inv x ⟨x.1, mem_reachOmega_self S₁ x.1⟩
    refine ⟨x.2, hy₂_nc, g, fun z₁ k ↦ ?_⟩
    let z₁_nc : NonConst₁ := ⟨z₁.1, hz_nonconst x z₁⟩
    rw [hV₁_nonconst z₁_nc k.1, hg z₁]
    have hcomp_eq : compOf z₁_nc = compOf x :=
      Subtype.ext (reachOmega_eq_of_mem S₁ z₁.2)
    rw [hmapTo₂_congr z₁_nc x hcomp_eq ⟨z₁.1, mem_reachOmega_self S₁ z₁.1⟩
      ⟨z₁.1, (reachOmega_eq_of_mem S₁ (mem_reachOmega_self S₁ x.1)).subset z₁.2⟩ rfl]
  have hex_big_of_comp_big : ∀ (c : Class₁),
      ((2 : Cardinal.{max u w}) ^ ℵ₀ ≤ Cardinal.lift.{max u w, u} #(Comp₁ c)) →
      ∃ z : reachOmega S₁ (rep₁ c).1,
        ∀ (hz_nc : ∀ t : IInf, z.1 ≠ d₁ t), classOf ⟨z.1, hz_nc⟩ ∈ TrueBigClass := by
    intro c hbig
    by_contra hno
    push Not at hno
    have _ : Countable (reachOmega S₁ (rep₁ c).1) :=
      (hS₁.countable_reachOmega (rep₁ c).1).to_subtype
    let emb : Comp₁ c → Σ z : reachOmega S₁ (rep₁ c).1,
        Fiber₁_raw (classOf ⟨z.1, hz_nonconst (rep₁ c) z⟩) := fun C₁ ↦
      let y₁ : NonConst₁ := Classical.choose C₁.2
      have hy₁_spec : Nonempty (PointedPOmegaIso S₁ P₁ d₁ S₁ P₁ d₁ (rep₁ c).1 y₁.1) ∧
          reachOmega S₁ y₁.1 = C₁.1 := Classical.choose_spec C₁.2
      let f : PointedPOmegaIso S₁ P₁ d₁ S₁ P₁ d₁ (rep₁ c).1 y₁.1 := Classical.choice hy₁_spec.1
      let Ω : Component₁ := ⟨C₁.1, y₁, hy₁_spec.2⟩
      have hb_in_y₁ : (base₁_raw Ω).1 ∈ reachOmega S₁ y₁.1 := by
        rw [hy₁_spec.2, ← hbase₁_raw Ω]; exact mem_reachOmega_self S₁ (base₁_raw Ω).1
      let z : reachOmega S₁ (rep₁ c).1 := f.symm.toOmegaIso ⟨(base₁_raw Ω).1, hb_in_y₁⟩
      have hz_iso_b : PointedPOmegaIso S₁ P₁ d₁ S₁ P₁ d₁ z.1 (base₁_raw Ω).1 := by
        have happly : (f.toOmegaIso z : W₁) = (base₁_raw Ω).1 :=
          congrArg Subtype.val (f.toOmegaIso.toEquiv.apply_symm_apply ⟨(base₁_raw Ω).1, hb_in_y₁⟩)
        exact castPointedPOmegaIsoRight happly (rerootPointedPOmegaIso f z)
      have hclass_b : classOf (base₁_raw Ω) = classOf ⟨z.1, hz_nonconst (rep₁ c) z⟩ :=
        Quotient.sound' ⟨hz_iso_b.symm⟩
      ⟨z, ⟨Ω, hclass_b⟩⟩
    have hemb_inj : Function.Injective emb := by
      intro C₁ C₁' heq
      have hΩ_eq : (emb C₁).2.1 = (emb C₁').2.1 :=
        Subtype.ext (congrArg (fun p ↦ p.2.1.1) heq)
      exact Subtype.ext (congrArg (Subtype.val : Component₁ → Set W₁) hΩ_eq)
    have hcomp_le_sum : Cardinal.lift.{max u w, u} #(Comp₁ c) ≤
        Cardinal.sum (fun z : reachOmega S₁ (rep₁ c).1 ↦
          Cardinal.lift.{max u w, u} #(Fiber₁_raw (classOf ⟨z.1, hz_nonconst (rep₁ c) z⟩))) := by
      have h1 := Cardinal.lift_le.{max u w, u}.mpr (Cardinal.mk_le_of_injective hemb_inj)
      rw [Cardinal.mk_sigma, Cardinal.lift_sum] at h1
      exact h1
    have hsum_lt_prod :
        Cardinal.sum (fun z : reachOmega S₁ (rep₁ c).1 ↦
          Cardinal.lift.{max u w, u} #(Fiber₁_raw (classOf ⟨z.1, hz_nonconst (rep₁ c) z⟩))) <
        Cardinal.prod (fun _ : reachOmega S₁ (rep₁ c).1 ↦ (2 : Cardinal.{max u w}) ^ ℵ₀) := by
      refine Cardinal.sum_lt_prod _ _ fun z ↦ ?_
      obtain ⟨_, hnot_big⟩ := hno z
      exact lt_of_not_ge hnot_big
    have hprod_le :
        Cardinal.prod (fun _ : reachOmega S₁ (rep₁ c).1 ↦ (2 : Cardinal.{max u w}) ^ ℵ₀) ≤
        (2 : Cardinal.{max u w}) ^ ℵ₀ := by
      rw [Cardinal.prod_const, Cardinal.lift_power, Cardinal.lift_two, Cardinal.lift_aleph0]
      have hreach_le : Cardinal.lift.{max u w, u} #(reachOmega S₁ (rep₁ c).1) ≤ ℵ₀ := by
        simp [Cardinal.mk_le_aleph0]
      calc ((2 : Cardinal.{max u w}) ^ ℵ₀) ^
              (Cardinal.lift.{max u w, u} #(reachOmega S₁ (rep₁ c).1))
          ≤ ((2 : Cardinal.{max u w}) ^ ℵ₀) ^ ℵ₀ :=
            Cardinal.power_le_power_left (Cardinal.power_ne_zero ℵ₀ two_ne_zero) hreach_le
        _ = (2 : Cardinal.{max u w}) ^ (ℵ₀ * ℵ₀) := Cardinal.power_mul.symm
        _ = (2 : Cardinal.{max u w}) ^ ℵ₀ := by rw [Cardinal.aleph0_mul_aleph0]
    exact not_lt_of_ge hbig ((hcomp_le_sum.trans_lt hsum_lt_prod).trans_le hprod_le)
  have hZ_surj : ∀ w₂ : W₂, ∃ w₁ : W₁, Z w₁ w₂ := by
    intro w₂
    dsimp only [Z]
    by_cases hw₂_const : ∃ t : IInf, w₂ = d₂ t
    · obtain ⟨t, rfl⟩ := hw₂_const
      exact ⟨d₁ t, Or.inl ⟨t, rfl, rfl⟩⟩
    · push Not at hw₂_const
      obtain ⟨x₁_raw, hx₁_nc, ⟨η_raw⟩⟩ := hex_1_of_2 w₂ hw₂_const
      let c₀ := classOf ⟨x₁_raw, hx₁_nc⟩
      have hrep_w₂ : Nonempty (PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ (rep₁ c₀).1 w₂) :=
        ⟨(hrep_iso ⟨x₁_raw, hx₁_nc⟩).some.trans η_raw⟩
      have hfrom_fiber : ∀ (c : Class₁) (C₂' : Comp₂ c)
          (hC₂'_eq : C₂'.1 = reachOmega S₂ w₂) (Ωf : Fiber₁ c)
          (hcol_eq : colOf c (matchFiber c Ωf) = colOf c C₂'),
          ∃ w₁ : W₁, (∀ t : IInf, w₁ ≠ d₁ t) ∧
            ∃ (f : PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ w₁ w₂),
              ∀ (u₁ : reachOmega S₁ w₁) (k : S_vars),
                u₁.1 ∈ V₁ k.1 ↔ (f.toOmegaIso u₁ : W₂) ∈ V₂ k.1 := by
        intro c C₂' hC₂'_eq Ωf hcol_eq
        let Ω := Ωf.1
        have hclass_Ω : classOf (base₁ Ω) = c := Ωf.2
        have hw₂_in_C₂' : w₂ ∈ reachOmega S₂ (root₂ c C₂') := by
          rw [(hroot₂_spec c C₂').2.2, hC₂'_eq]; exact mem_reachOmega_self S₂ w₂
        let z_rep : reachOmega S₁ (rep₁ c).1 :=
          (iso₂ c C₂').symm.toOmegaIso ⟨w₂, hw₂_in_C₂'⟩
        let w₁ : W₁ := ((isoOfFiber c Ωf).toOmegaIso z_rep : W₁)
        have hw₁_om_base : w₁ ∈ reachOmega S₁ (base₁ Ω).1 :=
          ((isoOfFiber c Ωf).toOmegaIso z_rep).2
        have hw₁_nc : ∀ t : IInf, w₁ ≠ d₁ t :=
          hz_nonconst (base₁ Ω) ⟨w₁, hw₁_om_base⟩
        let f_comb : PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ (base₁ Ω).1 (root₂ c C₂') :=
          (isoOfFiber c Ωf).symm.trans (iso₂ c C₂')
        have hf_comb_w₁ : (f_comb.toOmegaIso ⟨w₁, hw₁_om_base⟩ : W₂) = w₂ := by
          have hstep : f_comb.toOmegaIso ⟨w₁, hw₁_om_base⟩ =
              (iso₂ c C₂').toOmegaIso
                ((isoOfFiber c Ωf).symm.toOmegaIso ⟨w₁, hw₁_om_base⟩) := rfl
          have hw₁_sub : (⟨w₁, hw₁_om_base⟩ : reachOmega S₁ (base₁ Ω).1) =
              (isoOfFiber c Ωf).toOmegaIso z_rep := Subtype.ext rfl
          rw [hstep, hw₁_sub]
          have hinv : (isoOfFiber c Ωf).symm.toOmegaIso
              ((isoOfFiber c Ωf).toOmegaIso z_rep) = z_rep :=
            (isoOfFiber c Ωf).toOmegaIso.toEquiv.symm_apply_apply z_rep
          rw [hinv]
          exact congrArg Subtype.val
            ((iso₂ c C₂').toOmegaIso.toEquiv.apply_symm_apply ⟨w₂, hw₂_in_C₂'⟩)
        let g_w₂ := rerootPointedPOmegaIso f_comb ⟨w₁, hw₁_om_base⟩
        refine ⟨w₁, hw₁_nc, castPointedPOmegaIsoRight hf_comb_w₁ g_w₂, fun u₁ k ↦ ?_⟩
        rw [castPointedPOmegaIsoRight_apply, rerootPointedPOmegaIso_apply]
        let u_rep : reachOmega S₁ (rep₁ c).1 :=
          (isoOfFiber c Ωf).symm.toOmegaIso
            ⟨u₁.1, (reachOmega_eq_of_mem S₁ hw₁_om_base).subset u₁.2⟩
        have hcol_u : colOf c (matchFiber c Ωf) u_rep k = colOf c C₂' u_rep k :=
          congrFun (congrFun hcol_eq u_rep) k
        simp only [colOf, decide_eq_decide] at hcol_u
        let u₁_nc : NonConst₁ := ⟨u₁.1, hz_nonconst ⟨w₁, hw₁_nc⟩ u₁⟩
        have hcomp_u₁ : compOf u₁_nc = Ω := by
          apply Subtype.ext
          change reachOmega S₁ u₁.1 = Ω.1
          rw [reachOmega_eq_of_mem S₁ u₁.2, reachOmega_eq_of_mem S₁ hw₁_om_base, hbase₁_spec Ω]
        have hmap_u₁ : mapTo₂ u₁_nc ⟨u₁.1, mem_reachOmega_self S₁ u₁.1⟩ =
            ((iso₂ c (matchFiber c Ωf)).toOmegaIso u_rep : W₂) := by
          have hgen : ∀ (c₁ c₂ : Class₁) (hc' : c₁ = c₂)
              (Ω₁_a : Fiber₁ c₁) (Ω₁_b : Fiber₁ c₂) (hΩ' : HEq Ω₁_a Ω₁_b)
              (z_a : reachOmega S₁ (rep₁ c₁).1) (z_b : reachOmega S₁ (rep₁ c₂).1)
              (hz' : z_a.1 = z_b.1),
              ((iso₂ c₁ (matchFiber c₁ Ω₁_a)).toOmegaIso z_a : W₂) =
                ((iso₂ c₂ (matchFiber c₂ Ω₁_b)).toOmegaIso z_b : W₂) := by
            intro c₁ c₂ hc' Ω₁_a Ω₁_b hΩ' z_a z_b hz'
            subst hc'
            have hΩ_eq : Ω₁_a = Ω₁_b := eq_of_heq hΩ'
            subst hΩ_eq
            have hz_eq : z_a = z_b := Subtype.ext hz'
            subst hz_eq
            rfl
          have hΩf_heq : HEq (⟨compOf u₁_nc, rfl⟩ : Fiber₁ (classOf (base₁ (compOf u₁_nc)))) Ωf :=
            (Subtype.heq_iff_coe_eq (fun _ ↦ by rw [hcomp_u₁, hclass_Ω])).mpr hcomp_u₁
          have hz_eq_rep :
              ((isoOfFiber (classOf (base₁ (compOf u₁_nc))) ⟨compOf u₁_nc, rfl⟩).symm.toOmegaIso
                ⟨u₁.1, by
                  rw [hbase₁_spec (compOf u₁_nc)]; exact mem_reachOmega_self S₁ u₁.1⟩ : W₁) =
              (u_rep : W₁) := by
            have hgen_z : ∀ (c₁ c₂ : Class₁) (hc' : c₁ = c₂)
                (Ω₁_a : Fiber₁ c₁) (Ω₁_b : Fiber₁ c₂) (hΩ' : HEq Ω₁_a Ω₁_b)
                (w_a : reachOmega S₁ (base₁ Ω₁_a.1).1) (w_b : reachOmega S₁ (base₁ Ω₁_b.1).1)
                (hw' : w_a.1 = w_b.1),
                ((isoOfFiber c₁ Ω₁_a).symm.toOmegaIso w_a : W₁) =
                  ((isoOfFiber c₂ Ω₁_b).symm.toOmegaIso w_b : W₁) := by
              intro c₁ c₂ hc' Ω₁_a Ω₁_b hΩ' w_a w_b hw'
              subst hc'
              have hΩ_eq : Ω₁_a = Ω₁_b := eq_of_heq hΩ'
              subst hΩ_eq
              have hw_eq : w_a = w_b := Subtype.ext hw'
              subst hw_eq
              rfl
            exact hgen_z (classOf (base₁ (compOf u₁_nc))) c (by rw [hcomp_u₁, hclass_Ω])
              ⟨compOf u₁_nc, rfl⟩ Ωf hΩf_heq _ _ rfl
          exact hgen (classOf (base₁ (compOf u₁_nc))) c (by rw [hcomp_u₁, hclass_Ω])
            ⟨compOf u₁_nc, rfl⟩ Ωf hΩf_heq _ u_rep hz_eq_rep
        rw [hV₁_nonconst u₁_nc k.1, hmap_u₁, hcol_u]
        rfl
      have hfrom_big : ∀ (c : Class₁) (hc : c ∈ TrueBigClass)
          (C₂' : Comp₂ c) (hC₂'_eq : C₂'.1 = reachOmega S₂ w₂),
          ∃ w₁ : W₁, (∀ t : IInf, w₁ ≠ d₁ t) ∧
            ∃ (f : PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ w₁ w₂),
              ∀ (u₁ : reachOmega S₁ w₁) (k : S_vars),
                u₁.1 ∈ V₁ k.1 ↔ (f.toOmegaIso u₁ : W₂) ∈ V₂ k.1 := by
        intro c hc C₂' hC₂'_eq
        obtain ⟨Ωf, hcol_eq⟩ := hmatchFiber_big c hc C₂'
        exact hfrom_fiber c C₂' hC₂'_eq Ωf hcol_eq
      have hind : ∀ c : Class₁,
          ∀ (C₂' : Comp₂ c) (_ : C₂'.1 = reachOmega S₂ w₂),
          ∃ w₁ : W₁, (∀ t : IInf, w₁ ≠ d₁ t) ∧
            ∃ (f : PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ w₁ w₂),
              ∀ (u₁ : reachOmega S₁ w₁) (k : S_vars),
                u₁.1 ∈ V₁ k.1 ↔ (f.toOmegaIso u₁ : W₂) ∈ V₂ k.1 := by
        intro c
        let wf : WellFounded (WellOrderingRel : Class₁ → Class₁ → Prop) :=
          WellOrderingRel.isWellOrder.wf
        refine wf.induction (C := fun c ↦
          ∀ (C₂' : Comp₂ c) (_ : C₂'.1 = reachOmega S₂ w₂),
          ∃ w₁ : W₁, (∀ t : IInf, w₁ ≠ d₁ t) ∧
            ∃ (f : PointedPOmegaIso S₁ P₁ d₁ S₂ P₂ d₂ w₁ w₂),
              ∀ (u₁ : reachOmega S₁ w₁) (k : S_vars),
                u₁.1 ∈ V₁ k.1 ↔ (f.toOmegaIso u₁ : W₂) ∈ V₂ k.1) c fun c ih C₂' hC₂'_eq ↦ ?_
        by_cases hc_big : c ∈ TrueBigClass
        · exact hfrom_big c hc_big C₂' hC₂'_eq
        · rcases hex_habund c with hcomp_big | hbij
          · obtain ⟨z, hz_big⟩ := hex_big_of_comp_big c hcomp_big
            let z_nc : NonConst₁ := ⟨z.1, hz_nonconst (rep₁ c) z⟩
            let c₁ := classOf z_nc
            have hc₁_big : c₁ ∈ TrueBigClass := hz_big z_nc.2
            let η := iso₂ c C₂'
            let y₂' : W₂ := (η.toOmegaIso z).1
            have hy₂'_nc : ∀ t : IInf, y₂' ≠ d₂ t := fun t heq ↦
              notMem_reachOmega_of_isolated ((hroot₂_spec c C₂').1 t) (hd₂_iso t)
                (Set.mem_of_eq_of_mem heq.symm (η.toOmegaIso z).2)
            have hy₂'_reach : reachOmega S₂ y₂' = C₂'.1 :=
              (reachOmega_eq_of_mem S₂ (η.toOmegaIso z).2).trans (hroot₂_spec c C₂').2.2
            let C₂'' : Comp₂ c₁ := ⟨C₂'.1, y₂', hy₂'_nc,
              ⟨(hrep_iso z_nc).some.trans (rerootPointedPOmegaIso η z)⟩, hy₂'_reach⟩
            exact hfrom_big c₁ hc₁_big C₂'' hC₂'_eq
          · let C₁ := (Classical.choice hbij).symm C₂'
            let y₁ : NonConst₁ := Classical.choose C₁.2
            have hy₁_spec : Nonempty (PointedPOmegaIso S₁ P₁ d₁ S₁ P₁ d₁ (rep₁ c).1 y₁.1) ∧
                reachOmega S₁ y₁.1 = C₁.1 := Classical.choose_spec C₁.2
            let Ω : Component₁ := ⟨C₁.1, y₁, hy₁_spec.2⟩
            let c₁ := classOf (base₁ Ω)
            let η := iso₂ c C₂'
            obtain ⟨f_y⟩ := hy₁_spec.1
            have hb_in_y₁ : (base₁ Ω).1 ∈ reachOmega S₁ y₁.1 := by
              rw [hy₁_spec.2, ← hbase₁_spec Ω]; exact mem_reachOmega_self S₁ (base₁ Ω).1
            let z : reachOmega S₁ (rep₁ c).1 :=
              f_y.symm.toOmegaIso ⟨(base₁ Ω).1, hb_in_y₁⟩
            have hz_iso_b : PointedPOmegaIso S₁ P₁ d₁ S₁ P₁ d₁ z.1 (base₁ Ω).1 := by
              have happly : (f_y.toOmegaIso z : W₁) = (base₁ Ω).1 :=
                congrArg Subtype.val
                  (f_y.toOmegaIso.toEquiv.apply_symm_apply ⟨(base₁ Ω).1, hb_in_y₁⟩)
              exact castPointedPOmegaIsoRight happly (rerootPointedPOmegaIso f_y z)
            let y₂' : W₂ := (η.toOmegaIso z).1
            have hy₂'_nc : ∀ t : IInf, y₂' ≠ d₂ t := fun t heq ↦
              notMem_reachOmega_of_isolated ((hroot₂_spec c C₂').1 t) (hd₂_iso t)
                (Set.mem_of_eq_of_mem heq.symm (η.toOmegaIso z).2)
            have hy₂'_reach : reachOmega S₂ y₂' = C₂'.1 :=
              (reachOmega_eq_of_mem S₂ (η.toOmegaIso z).2).trans (hroot₂_spec c C₂').2.2
            let C₂'' : Comp₂ c₁ := ⟨C₂'.1, y₂', hy₂'_nc,
              ⟨(hrep_iso (base₁ Ω)).some.trans (hz_iso_b.symm.trans (rerootPointedPOmegaIso η z))⟩,
              hy₂'_reach⟩
            by_cases hc₁_big : c₁ ∈ TrueBigClass
            · exact hfrom_big c₁ hc₁_big C₂'' hC₂'_eq
            · have hno_big_Ω : ¬ ∃ z₁ : NonConst₁, z₁.1 ∈ Ω.1 ∧ classOf z₁ ∈ TrueBigClass :=
                fun ⟨z₁, hz₁_mem, hz₁_big⟩ ↦ hc₁_big (hbase₁_big Ω z₁ hz₁_mem hz₁_big)
              have hy₁_mem_Ω : y₁.1 ∈ Ω.1 := by
                rw [← hy₁_spec.2]; exact mem_reachOmega_self S₁ y₁.1
              have hy₁_class : classOf y₁ = c :=
                (Quotient.sound' hy₁_spec.1).symm.trans (Quotient.out_eq c)
              rcases hbase₁_min Ω hno_big_Ω y₁ hy₁_mem_Ω with heq | hlt
              · have hc₁_eq : c₁ = c := heq.trans hy₁_class
                let Ωf : Fiber₁ c := ⟨Ω, hc₁_eq⟩
                have hmatch_eq : matchFiber c Ωf = C₂' := by
                  rw [hmatchFiber_bij c hc_big hbij Ωf]
                  have hsub_eq : (⟨Ωf.1.1, base₁ Ωf.1,
                      ⟨isoOfFiber c Ωf⟩, hbase₁_spec Ωf.1⟩ : Comp₁ c) = C₁ :=
                    Subtype.ext rfl
                  rw [hsub_eq]
                  exact (Classical.choice hbij).apply_symm_apply C₂'
                exact hfrom_fiber c C₂' hC₂'_eq Ωf (congrArg (colOf c) hmatch_eq)
              · rw [hy₁_class] at hlt
                exact ih c₁ hlt C₂'' hC₂'_eq
      obtain ⟨w₁, hw₁_nc, f, hf⟩ := hind c₀ ⟨reachOmega S₂ w₂, w₂, hw₂_const, hrep_w₂, rfl⟩ rfl
      exact ⟨w₁, Or.inr ⟨hw₁_nc, hw₂_const, f, hf⟩⟩
  refine ⟨V₁, {(z₁, z₂) | Z z₁ z₂}, ?_, fun w₂ ↦ hZ_surj w₂⟩
  intro z₁ z₂ hz
  dsimp only [Z] at hz
  rcases hz with ⟨t, rfl, rfl⟩ | ⟨hz₁_nc, hz₂_nc, f, hf_val⟩
  · refine ⟨fun k _ ↦ hV₁_const t k, fun w₁' hw₁' ↦ ?_, fun w₂' hw₂' ↦ ?_⟩
    · rcases hw₁' with hS | hP
      · exact False.elim ((hd₁_iso t w₁').1 hS)
      · by_cases hw₁'_const : ∃ t' : IInf, w₁' = d₁ t'
        · obtain ⟨t', rfl⟩ := hw₁'_const
          exact ⟨d₂ t', Or.inr ((hP_const t t').mp hP), Or.inl ⟨t', rfl, rfl⟩⟩
        · push Not at hw₁'_const
          let w₂' := mapTo₂ ⟨w₁', hw₁'_const⟩ ⟨w₁', mem_reachOmega_self S₁ w₁'⟩
          have hw₁'_Z : Z w₁' w₂' := hmem_Z_mapTo₂ ⟨w₁', hw₁'_const⟩
          have hw₁'_Z_copy : Z w₁' w₂' := hw₁'_Z
          dsimp only [Z] at hw₁'_Z
          rcases hw₁'_Z with ⟨t', ht', _⟩ | ⟨_, _, f', _⟩
          · exact False.elim (hw₁'_const t' ht')
          · have hP₂ : (d₂ t, w₂') ∈ P₂ := by
              have hrel := (f'.map_right_rel_iff t ⟨w₁', mem_reachOmega_self S₁ w₁'⟩).mpr hP
              simpa [f'.apply_root] using hrel
            exact ⟨w₂', Or.inr hP₂, hw₁'_Z_copy⟩
    · rcases hw₂' with hS | hP
      · exact False.elim ((hd₂_iso t w₂').1 hS)
      · by_cases hw₂'_const : ∃ t' : IInf, w₂' = d₂ t'
        · obtain ⟨t', rfl⟩ := hw₂'_const
          exact ⟨d₁ t', Or.inr ((hP_const t t').mpr hP), Or.inl ⟨t', rfl, rfl⟩⟩
        · push Not at hw₂'_const
          obtain ⟨w₁', hw₁'_Z⟩ := hZ_surj w₂'
          have hw₁'_Z_copy : Z w₁' w₂' := hw₁'_Z
          dsimp only [Z] at hw₁'_Z
          rcases hw₁'_Z with ⟨t', _, ht'⟩ | ⟨_, _, f', _⟩
          · exact False.elim (hw₂'_const t' ht')
          · have hP₁ : (d₁ t, w₁') ∈ P₁ :=
              (f'.map_right_rel_iff t ⟨w₁', mem_reachOmega_self S₁ w₁'⟩).mp
                (by simpa [f'.apply_root] using hP)
            exact ⟨w₁', Or.inr hP₁, hw₁'_Z_copy⟩
  · dsimp only at hz₁_nc hz₂_nc f hf_val
    refine ⟨fun k hk ↦ by simpa [f.apply_root] using hf_val ⟨z₁, mem_reachOmega_self S₁ z₁⟩ ⟨k, hk⟩,
      fun w₁' hw₁' ↦ ?_, fun w₂' hw₂' ↦ ?_⟩
    · rcases hw₁' with hS | hP
      · have hw₁'_om : w₁' ∈ reachOmega S₁ z₁ :=
          reachBall_subset_reachOmega S₁ 1 z₁ (reachIn_one_iff.mpr (Or.inr (Or.inl hS)))
        let w₂' := (f.toOmegaIso ⟨w₁', hw₁'_om⟩ : W₂)
        have hw₂'_S : (z₂, w₂') ∈ S₂ := by
          have hrel := (f.map_rel_iff ⟨z₁, mem_reachOmega_self S₁ z₁⟩ ⟨w₁', hw₁'_om⟩).mpr hS
          simpa [f.apply_root] using hrel
        have hw₁'_nc : ∀ t : IInf, w₁' ≠ d₁ t :=
          hz_nonconst ⟨z₁, hz₁_nc⟩ ⟨w₁', hw₁'_om⟩
        have hw₂'_nc : ∀ t : IInf, w₂' ≠ d₂ t := by
          intro t heq
          have hmem : d₂ t ∈ reachOmega S₂ z₂ := heq ▸ (f.toOmegaIso ⟨w₁', hw₁'_om⟩).2
          exact notMem_reachOmega_of_isolated (hz₂_nc t) (hd₂_iso t) hmem
        refine ⟨w₂', Or.inl hw₂'_S, Or.inr ⟨hw₁'_nc, hw₂'_nc,
          rerootPointedPOmegaIso f ⟨w₁', hw₁'_om⟩, fun u₁ k ↦ ?_⟩⟩
        rw [rerootPointedPOmegaIso_apply]
        exact hf_val ⟨u₁.1, (reachOmega_eq_of_mem S₁ hw₁'_om).subset u₁.2⟩ k
      · rcases hP₁_end _ _ hP with ⟨t, ht⟩ | ⟨t, rfl⟩
        · exact False.elim (hz₁_nc t ht)
        · have hP₂ : (z₂, d₂ t) ∈ P₂ := by
            have hrel := (f.map_left_rel_iff ⟨z₁, mem_reachOmega_self S₁ z₁⟩ t).mpr hP
            simpa [f.apply_root] using hrel
          exact ⟨d₂ t, Or.inr hP₂, Or.inl ⟨t, rfl, rfl⟩⟩
    · rcases hw₂' with hS | hP
      · have hw₂'_om : w₂' ∈ reachOmega S₂ z₂ :=
          reachBall_subset_reachOmega S₂ 1 z₂ (reachIn_one_iff.mpr (Or.inr (Or.inl hS)))
        let w₁' := (f.symm.toOmegaIso ⟨w₂', hw₂'_om⟩ : W₁)
        have hw₁'_om : w₁' ∈ reachOmega S₁ z₁ := (f.symm.toOmegaIso ⟨w₂', hw₂'_om⟩).2
        have hf_w₁' : (f.toOmegaIso ⟨w₁', hw₁'_om⟩ : W₂) = w₂' :=
          congrArg Subtype.val (f.toOmegaIso.toEquiv.apply_symm_apply ⟨w₂', hw₂'_om⟩)
        have hw₁'_S : (z₁, w₁') ∈ S₁ :=
          (f.map_rel_iff ⟨z₁, mem_reachOmega_self S₁ z₁⟩ ⟨w₁', hw₁'_om⟩).mp
            (by simpa [f.apply_root, hf_w₁'] using hS)
        let g := rerootPointedPOmegaIso f ⟨w₁', hw₁'_om⟩
        have hw₁'_nc : ∀ t : IInf, w₁' ≠ d₁ t :=
          hz_nonconst ⟨z₁, hz₁_nc⟩ ⟨w₁', hw₁'_om⟩
        have hw₂'_nc : ∀ t : IInf, w₂' ≠ d₂ t := by
          intro t heq
          have hmem : d₂ t ∈ reachOmega S₂ z₂ := heq ▸ hw₂'_om
          exact notMem_reachOmega_of_isolated (hz₂_nc t) (hd₂_iso t) hmem
        refine ⟨w₁', Or.inl hw₁'_S, Or.inr ⟨hw₁'_nc, hw₂'_nc,
          castPointedPOmegaIsoRight hf_w₁' g, fun u₁ k ↦ ?_⟩⟩
        rw [castPointedPOmegaIsoRight_apply, rerootPointedPOmegaIso_apply]
        exact hf_val ⟨u₁.1, (reachOmega_eq_of_mem S₁ hw₁'_om).subset u₁.2⟩ k
      · rcases hP₂_end _ _ hP with ⟨t, ht⟩ | ⟨t, rfl⟩
        · exact False.elim (hz₂_nc t ht)
        · have hP₁ : (z₁, d₁ t) ∈ P₁ :=
            (f.map_left_rel_iff ⟨z₁, mem_reachOmega_self S₁ z₁⟩ t).mp
              (by simpa [f.apply_root] using hP)
          exact ⟨d₁ t, Or.inr hP₁, Or.inl ⟨t, rfl, rfl⟩⟩

end PointedPOmegaBisimulation

end Papers.arxiv_2502_09451
