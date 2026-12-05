module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saak Gabriyelyan, Evgenii Reznichenko,
   "Functions on products $X \times Y$ with applications to Ascoli spaces,
   $k_{\mathbb{R}}$-spaces and $s_{\mathbb{R}}$-spaces", arXiv:2507.09670,
   https://arxiv.org/abs/2507.09670. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09670.Preliminaries
public import PaperLib.Topology.Compactness.Metacompact
public import PaperLib.Topology.Compactness.FeeblyCompact
public import PaperLib.Topology.ContinuousMap.AscoliSpace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# $\omega$-Bounded Powers of $\omega_1$ and Stabilization on $\omega_1$-Products

This module formalizes Remark `rem:kR-1` (i) of Gabriyelyan and Reznichenko,
*"Functions on products $X \times Y$ with applications to Ascoli spaces,
$k_{\mathbb{R}}$-spaces and $s_{\mathbb{R}}$-spaces"* (`arXiv:2507.09670`), together with
the countable-prefix stabilization theorem for sequentially continuous functions on
$\omega_1$-indexed products:

1. **`omegaBoundedSpace_pi`** and **`omegaBoundedSpace_firstUncountableOrdinal`**:
   arbitrary products of $\omega$-bounded spaces are $\omega$-bounded, and $\omega_1$
   (`FirstUncountableOrdinal`) is $\omega$-bounded.
2. **`rem_kR_1_i` (`\label{rem:kR-1}` (i))**: $X = \omega_1^{\aleph_2}$ is an
   $\omega$-bounded $s_{\mathbb{R}}$-space that is not a $k$-space
   (`¬ CompactlyGeneratedSpace X`).
3. **`exists_trunc_eq_of_sContinuous`**: every sequentially continuous function on an
   $\omega_1$-indexed product stabilizes after a countable initial segment.
-/

public section

namespace Papers.arxiv_2507_09670

open TopologicalSpace Filter Topology Set
open scoped Cardinal

/-! ### 1. Remark `rem:kR-1` (i): $\omega_1^{\aleph_2}$ is $\omega$-bounded and $s_{\mathbb{R}}$ -/

section OmegaOnePowerAlephTwo

/-- Arbitrary products of $\omega$-bounded spaces are $\omega$-bounded. -/
theorem omegaBoundedSpace_pi (ι : Type*) (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    [∀ i, OmegaBoundedSpace (X i)] : OmegaBoundedSpace (∀ i, X i) := ⟨fun A hA ↦ by
  let B : Set (∀ i, X i) := Set.univ.pi fun i ↦ closure (Function.eval i '' A)
  have hB_closed : IsClosed B := isClosed_set_pi fun _ _ ↦ isClosed_closure
  have hB_comp : IsCompact B := isCompact_univ_pi fun i ↦
    OmegaBoundedSpace.isCompact_closure_of_countable _ (hA.image (Function.eval i))
  have hAB : A ⊆ B := fun x hx i _ ↦ subset_closure ⟨x, hx, rfl⟩
  exact hB_comp.of_isClosed_subset isClosed_closure (closure_minimal hAB hB_closed)⟩

/-- `FirstUncountableOrdinal` ($\omega_1$ with the order topology) is $\omega$-bounded. -/
theorem omegaBoundedSpace_firstUncountableOrdinal : OmegaBoundedSpace FirstUncountableOrdinal :=
  ⟨fun A hA ↦ by
    by_cases hAne : A.Nonempty
    · have : Countable A := hA.to_subtype
      have : Nonempty A := hAne.to_subtype
      obtain ⟨f, hf⟩ := exists_surjective_nat A
      let b : Ordinal.{0} := ⨆ n : ℕ, (f n).1.1
      have hb_lt : b < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
        rw [Cardinal.ord_aleph]
        refine Ordinal.iSup_lt_omega_one fun n ↦ ?_
        rw [← Cardinal.ord_aleph]
        exact (f n).1.2
      let b₀ : FirstUncountableOrdinal := ⟨b, hb_lt⟩
      have hsub : A ⊆ Set.Iic b₀ := by
        intro a ha
        obtain ⟨n, hn⟩ := hf ⟨a, ha⟩
        change a.1 ≤ b
        rw [← congrArg (fun z : A ↦ z.1.1) hn]
        exact le_ciSup Ordinal.bddAbove_of_small n
      have hIic_comp : IsCompact (Set.Iic b₀) := by
        rw [Subtype.isCompact_iff]
        have heq : (Subtype.val : FirstUncountableOrdinal → Ordinal.{0}) '' Set.Iic b₀ =
            Set.Icc 0 b := by
          ext o
          simp only [mem_image, mem_Iic, Subtype.exists, exists_and_right, exists_eq_right,
            mem_Icc, zero_le, true_and]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨lt_of_le_of_lt h hb_lt, h⟩⟩
        rw [heq]
        exact isCompact_Icc
      exact hIic_comp.of_isClosed_subset isClosed_closure (closure_minimal hsub isClosed_Iic)
    · rw [Set.not_nonempty_iff_eq_empty] at hAne
      subst hAne
      simp⟩

private def zeroOrd : FirstUncountableOrdinal :=
  ⟨0, (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).bot_lt⟩

private def succOrd (x : FirstUncountableOrdinal) : FirstUncountableOrdinal :=
  ⟨Order.succ x.1, (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt x.2⟩

private lemma lt_succOrd (x : FirstUncountableOrdinal) : x < succOrd x :=
  Order.lt_succ x.1

private lemma lt_succOrd_iff {x y : FirstUncountableOrdinal} : x < succOrd y ↔ x ≤ y :=
  Order.lt_succ_iff (a := x.1) (b := y.1)

private lemma isOpen_singleton_zero_firstUncountableOrdinal :
    IsOpen ({zeroOrd} : Set FirstUncountableOrdinal) := by
  have h1 : (1 : Ordinal.{0}) < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
    rw [Cardinal.lt_ord, Ordinal.card_one]
    exact (Cardinal.natCast_lt_aleph0 (n := 1)).trans (by simp)
  have heq : ({zeroOrd} : Set FirstUncountableOrdinal) =
      Set.Iio (⟨1, h1⟩ : FirstUncountableOrdinal) := by
    ext y
    simp only [mem_singleton_iff, mem_Iio, Subtype.ext_iff, zeroOrd]
    change y.1 = 0 ↔ y.1 < 1
    refine ⟨fun h ↦ h ▸ zero_lt_one, fun hlt ↦ ?_⟩
    by_contra hne
    have hsucc0 : Order.succ (0 : Ordinal.{0}) = 1 := by simp
    conv_rhs at hlt => rw [← hsucc0]
    exact hne (nonpos_iff_eq_zero.mp (Order.lt_succ_iff.mp hlt))
  rw [heq]
  exact isOpen_Iio

/-- Canonical equivalence between the index type of cardinality $\aleph_1$ and $\omega_1$. -/
noncomputable def omegaOneEquivOrdinal :
    (Cardinal.aleph.{0} 1).out ≃ FirstUncountableOrdinal :=
  (Equiv.ulift.symm).trans (Classical.choice (Cardinal.eq.mp (by
    rw [Cardinal.mk_uLift, Cardinal.mk_out, Cardinal.lift_aleph, Ordinal.lift_one]
    change Cardinal.aleph.{1} 1 = #(Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord)
    rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord, Cardinal.lift_aleph, Ordinal.lift_one])))

private lemma countable_Iic_firstUncountableOrdinal (b₀ : FirstUncountableOrdinal) :
    (Set.Iic b₀).Countable := by
  rw [Set.Countable, ← Cardinal.mk_le_aleph0_iff]
  have hsucc : Order.succ b₀.1 < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
    (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt b₀.2
  have hcard : (Order.succ b₀.1).card ≤ Cardinal.aleph0 := by
    have hlt : (Order.succ b₀.1).card < Cardinal.aleph 1 := Cardinal.lt_ord.mp hsucc
    have h1 : Cardinal.aleph.{0} 1 = Order.succ (Cardinal.aleph0.{0}) := by simp
    exact Order.lt_succ_iff.mp (h1 ▸ hlt)
  let g : Set.Iic b₀ → Set.Iio (Order.succ b₀.1) :=
    fun x ↦ ⟨x.1.1, Order.lt_succ_of_le (show x.1.1 ≤ b₀.1 from x.2)⟩
  have hinj : Function.Injective g := fun _ _ hab ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : Set.Iio (Order.succ b₀.1) ↦ z.1) hab))
  calc
    #(Set.Iic b₀) ≤ #(Set.Iio (Order.succ b₀.1)) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.lift.{1, 0} (Order.succ b₀.1).card := Ordinal.cardinalMk_Iio _
    _ ≤ Cardinal.lift.{1, 0} Cardinal.aleph0 := Cardinal.lift_le.mpr hcard
    _ = Cardinal.aleph0.{1} := Cardinal.lift_aleph0

private lemma mk_Iic_aleph_two_le_aleph_one
    (α : (Cardinal.aleph.{0} 2).ord.ToType) :
    #(Set.Iic α) ≤ Cardinal.aleph.{0} 1 := by
  let κ := Cardinal.aleph.{0} 2
  let o : Ordinal.{0} := α.toOrd.1
  have ho_lt : o < κ.ord := α.toOrd.2
  have hsucc_lt : Order.succ o < κ.ord :=
    (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 2)).succ_lt ho_lt
  have hsucc_card : (Order.succ o).card ≤ Cardinal.aleph.{0} 1 := by
    have h1 : (Order.succ o).card < κ := Cardinal.lt_ord.mp hsucc_lt
    have h2 : (2 : Ordinal.{0}) = 1 + 1 := one_add_one_eq_two.symm
    have hsucc : κ = Order.succ (Cardinal.aleph.{0} 1) := by
      simp [κ, h2]
    rw [hsucc, Order.lt_succ_iff] at h1
    exact h1
  have hsub : Set.Iic α ⊆ Set.Iio (Ordinal.ToType.mk ⟨Order.succ o, hsucc_lt⟩) := by
    intro β hβ
    have hβ' : β.toOrd ≤ α.toOrd := Ordinal.ToType.mk.symm.le_iff_le.mp hβ
    have hlt' : β.toOrd < ⟨Order.succ o, hsucc_lt⟩ :=
      Subtype.mk_lt_mk.mpr (Order.lt_succ_of_le hβ')
    have hlt'' : Ordinal.ToType.mk β.toOrd < Ordinal.ToType.mk ⟨Order.succ o, hsucc_lt⟩ :=
      Ordinal.ToType.mk.lt_iff_lt.mpr hlt'
    simpa [Ordinal.ToType.mk.apply_symm_apply] using hlt''
  let g : ULift.{1, 0} (Set.Iio (Ordinal.ToType.mk ⟨Order.succ o, hsucc_lt⟩)) →
      Set.Iio (Order.succ o) :=
    fun x ↦ ⟨x.down.1.toOrd.1, by
      have hx : Ordinal.ToType.mk x.down.1.toOrd <
          Ordinal.ToType.mk ⟨Order.succ o, hsucc_lt⟩ := by
        simpa [Ordinal.ToType.mk.apply_symm_apply] using x.down.2
      exact Subtype.mk_lt_mk.mp (Ordinal.ToType.mk.lt_iff_lt.mp hx)⟩
  have hinj : Function.Injective g := fun _ _ hab ↦
    ULift.ext (Subtype.ext (Ordinal.ToType.mk.symm.injective
      (Subtype.ext (congrArg (fun z : Set.Iio (Order.succ o) ↦ z.1) hab))))
  have h1 : #(Set.Iic α) ≤ #(Set.Iio (Ordinal.ToType.mk ⟨Order.succ o, hsucc_lt⟩)) :=
    Cardinal.mk_le_mk_of_subset hsub
  have h2 : #(Set.Iio (Ordinal.ToType.mk ⟨Order.succ o, hsucc_lt⟩)) ≤ (Order.succ o).card := by
    have hlift : #(ULift.{1, 0} (Set.Iio (Ordinal.ToType.mk ⟨Order.succ o, hsucc_lt⟩))) ≤
        #(Set.Iio (Order.succ o)) := Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_uLift, Ordinal.cardinalMk_Iio, Cardinal.lift_le] at hlift
    exact hlift
  exact (h1.trans h2).trans hsucc_card

private lemma bddAbove_of_mk_le_aleph_one
    (S : Set (Cardinal.aleph.{0} 2).ord.ToType)
    (hS : #S ≤ Cardinal.aleph.{0} 1) :
    BddAbove S := by
  let κ := Cardinal.aleph.{0} 2
  have hreg : κ.IsRegular := by
    have h2 : (2 : Ordinal.{0}) = 1 + 1 := one_add_one_eq_two.symm
    simpa [κ, h2] using Cardinal.isRegular_aleph_add_one.{0} (1 : Ordinal.{0})
  have hcof_type : Order.cof κ.ord.ToType = κ := by
    rw [Ordinal.cof_toType, hreg.cof_ord]
  by_contra hnot
  have hcof : IsCofinal S := fun b ↦ by
    have hnb : ¬ ∀ a ∈ S, a ≤ b := fun hub ↦ hnot ⟨b, hub⟩
    push Not at hnb
    obtain ⟨a, haS, hba⟩ := hnb
    exact ⟨a, haS, le_of_lt hba⟩
  have hle : κ ≤ Cardinal.aleph.{0} 1 := by
    calc κ = Order.cof κ.ord.ToType := hcof_type.symm
      _ ≤ #S := Order.cof_le hcof
      _ ≤ Cardinal.aleph.{0} 1 := hS
  exact not_lt_of_ge hle (Cardinal.aleph_lt_aleph.mpr one_lt_two)

private lemma exists_gt_of_bddAbove_aleph_two
    {S : Set (Cardinal.aleph.{0} 2).ord.ToType} (hS : BddAbove S) :
    ∃ η : (Cardinal.aleph.{0} 2).ord.ToType, ∀ ξ ∈ S, ξ < η := by
  obtain ⟨u, hu⟩ := hS
  have hsucc : Order.succ u.toOrd.1 < (Cardinal.aleph.{0} 2).ord :=
    (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 2)).succ_lt u.toOrd.2
  let η : (Cardinal.aleph.{0} 2).ord.ToType := Ordinal.ToType.mk ⟨Order.succ u.toOrd.1, hsucc⟩
  have hu_lt : u < η := by
    have h1 : u.toOrd < ⟨Order.succ u.toOrd.1, hsucc⟩ := Subtype.mk_lt_mk.mpr (Order.lt_succ _)
    have h2 := Ordinal.ToType.mk.lt_iff_lt.mpr h1
    simpa [η, Ordinal.ToType.mk.apply_symm_apply] using h2
  exact ⟨η, fun ξ hξ ↦ lt_of_le_of_lt (hu hξ) hu_lt⟩

private lemma not_compactlyGeneratedSpace_pi_omega1_aleph_two :
    ¬ CompactlyGeneratedSpace ((Cardinal.aleph.{0} 2).out → FirstUncountableOrdinal) := by
  classical
  let Ω₂ := (Cardinal.aleph.{0} 2).ord.ToType
  let X := Ω₂ → FirstUncountableOrdinal
  have hΩ₂_mk : #Ω₂ = Cardinal.aleph.{0} 2 := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  obtain ⟨e₂⟩ := Cardinal.eq.mp ((Cardinal.mk_out (Cardinal.aleph.{0} 2)).trans hΩ₂_mk.symm)
  let hHomeo : ((Cardinal.aleph.{0} 2).out → FirstUncountableOrdinal) ≃ₜ X :=
    Homeomorph.piCongrLeft (Y := fun _ : Ω₂ ↦ FirstUncountableOrdinal) e₂
  intro hCG_out
  have hCG : CompactlyGeneratedSpace X :=
    compactlyGeneratedSpace_of_coinduced hHomeo.continuous
      hHomeo.isQuotientMap.isCoinducing.eq_coinduced
  have hex_emb : ∀ ξ : Ω₂, Nonempty (Set.Iic ξ ↪ FirstUncountableOrdinal) := by
    intro ξ
    have hle : #(Set.Iic ξ) ≤ #(Set.univ : Set (Cardinal.aleph.{0} 1).out) := by
      rw [Cardinal.mk_univ, Cardinal.mk_out]
      exact mk_Iic_aleph_two_le_aleph_one ξ
    obtain ⟨S, -, hSmk⟩ := Cardinal.le_mk_iff_exists_subset.mp hle
    obtain ⟨e⟩ := Cardinal.eq.mp hSmk.symm
    exact ⟨(e.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))).trans
      omegaOneEquivOrdinal.toEmbedding⟩
  let f : ∀ ξ : Ω₂, Set.Iic ξ ↪ FirstUncountableOrdinal :=
    fun ξ ↦ Classical.choice (hex_emb ξ)
  let hf_inj : ∀ ξ : Ω₂, Function.Injective (f ξ) := fun ξ ↦ (f ξ).injective
  let xPt : Ω₂ → X := fun η ξ ↦
    if h : η ≤ ξ then succOrd (f ξ ⟨η, h⟩) else zeroOrd
  have hxPt_eq_zero_iff : ∀ (η ξ : Ω₂), xPt η ξ = zeroOrd ↔ ξ < η := by
    intro η ξ
    dsimp only [xPt]
    split_ifs with h
    · refine ⟨fun heq ↦ False.elim ?_, fun hlt ↦ False.elim (not_le_of_gt hlt h)⟩
      have hpos : zeroOrd < succOrd (f ξ ⟨η, h⟩) :=
        lt_of_le_of_lt (show (0 : Ordinal.{0}) ≤ (f ξ ⟨η, h⟩).1 from zero_le (a := (f ξ ⟨η, h⟩).1))
          (lt_succOrd (f ξ ⟨η, h⟩))
      exact ne_of_gt hpos heq
    · exact ⟨fun _ ↦ not_le.mp h, fun _ ↦ rfl⟩
  let Astar : Set X := ⋃ η₀ : Ω₂, closure (xPt '' Set.Iic η₀)
  let z0 : X := fun _ ↦ zeroOrd
  have hz0_notA : z0 ∉ Astar := by
    rintro ⟨_, ⟨η₀, rfl⟩, hz0_cl⟩
    have hUo : IsOpen {w : X | w η₀ = zeroOrd} := by
      change IsOpen ((fun w : X ↦ w η₀) ⁻¹' {zeroOrd})
      exact isOpen_singleton_zero_firstUncountableOrdinal.preimage (continuous_apply η₀)
    obtain ⟨w, hwU, η, hη, rfl⟩ :=
      mem_closure_iff_nhds.mp hz0_cl _ (hUo.mem_nhds rfl)
    have hlt : η₀ < η := (hxPt_eq_zero_iff η η₀).mp hwU
    exact not_lt_of_ge hη hlt
  have hz0_clA : z0 ∈ closure Astar := by
    rw [mem_closure_iff_nhds]
    intro U hU
    rw [nhds_pi, Filter.mem_pi'] at hU
    obtain ⟨F, V, hV, hFV⟩ := hU
    have hF_bdd : BddAbove (F : Set Ω₂) := bddAbove_of_mk_le_aleph_one (F : Set Ω₂)
      ((Cardinal.mk_le_aleph0_iff.mpr F.finite_toSet.countable).trans
        (Cardinal.aleph0_le_aleph 1))
    obtain ⟨η₀, hη₀⟩ := exists_gt_of_bddAbove_aleph_two hF_bdd
    refine ⟨xPt η₀, hFV fun ξ hξ ↦ ?_,
      mem_iUnion.mpr ⟨η₀, subset_closure ⟨η₀, mem_Iic.mpr le_rfl, rfl⟩⟩⟩
    have hzero : xPt η₀ ξ = zeroOrd :=
      (hxPt_eq_zero_iff η₀ ξ).mpr (hη₀ ξ (Finset.mem_coe.mp hξ))
    rw [hzero]
    exact mem_of_mem_nhds (hV ξ)
  have hAstar_closed : IsClosed Astar := by
    refine hCG.isClosed fun K hK ↦ ?_
    have hex_b : ∀ ξ : Ω₂, ∃ b : FirstUncountableOrdinal, ∀ x ∈ K, x ξ ≤ b := by
      intro ξ
      have hKξ : IsCompact (Function.eval ξ '' K) := hK.image (continuous_apply ξ)
      obtain ⟨F, hF⟩ := hKξ.elim_finite_subcover (fun b : FirstUncountableOrdinal ↦ Set.Iio b)
        (fun _ ↦ isOpen_Iio) fun y _ ↦ mem_iUnion.mpr ⟨succOrd y, lt_succOrd y⟩
      let F' : Finset FirstUncountableOrdinal := insert zeroOrd F
      refine ⟨F'.sup' (Finset.insert_nonempty _ _) id, fun x hxK ↦ ?_⟩
      have hmem := hF ⟨x, hxK, rfl⟩
      simp only [mem_iUnion, exists_prop, mem_Iio] at hmem
      obtain ⟨b, hbF, hxb⟩ := hmem
      exact le_trans (le_of_lt hxb) (Finset.le_sup' id (Finset.mem_insert_of_mem hbF))
    choose b hb using hex_b
    have hΩ₁_mk : #FirstUncountableOrdinal = Cardinal.aleph.{1} 1 := by
      change #(Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord) = Cardinal.aleph.{1} 1
      rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord, Cardinal.lift_aleph, Ordinal.lift_one]
    have hex_β₀ : ∃ β₀ : FirstUncountableOrdinal, ¬ BddAbove {ξ : Ω₂ | b ξ = β₀} := by
      by_contra hall
      push Not at hall
      choose u hu using hall
      have huniv : (Set.univ : Set Ω₂) = ⋃ β : FirstUncountableOrdinal, {ξ : Ω₂ | b ξ = β} := by
        ext ξ
        simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
        exact ⟨b ξ, rfl⟩
      have hle_sum : Cardinal.lift.{1, 0} #(Set.univ : Set Ω₂) ≤
          Cardinal.sum fun β : FirstUncountableOrdinal ↦ #{ξ : Ω₂ | b ξ = β} := by
        rw [huniv]
        calc Cardinal.lift.{1, 0} #(⋃ β : FirstUncountableOrdinal, {ξ : Ω₂ | b ξ = β})
            = #(ULift.{1, 0} (⋃ β : FirstUncountableOrdinal, {ξ : Ω₂ | b ξ = β})) :=
              (Cardinal.mk_uLift _).symm
          _ ≤ #(Σ β : FirstUncountableOrdinal, {ξ : Ω₂ | b ξ = β}) :=
              Cardinal.mk_le_of_injective
                (f := fun x ↦ ⟨Classical.choose (mem_iUnion.mp x.down.2),
                  ⟨x.down.1, Classical.choose_spec (mem_iUnion.mp x.down.2)⟩⟩)
                fun a b hab ↦ ULift.ext (Subtype.ext (congrArg (fun z ↦ z.2.1) hab))
          _ = Cardinal.sum fun β : FirstUncountableOrdinal ↦ #{ξ : Ω₂ | b ξ = β} :=
              Cardinal.mk_sigma _
      have hfib_le : ∀ β : FirstUncountableOrdinal,
          #{ξ : Ω₂ | b ξ = β} ≤ Cardinal.aleph.{0} 1 := by
        intro β
        have hsub : {ξ : Ω₂ | b ξ = β} ⊆ Set.Iic (u β) := fun ξ hξ ↦ hu β hξ
        exact (Cardinal.mk_le_mk_of_subset hsub).trans (mk_Iic_aleph_two_le_aleph_one (u β))
      have hsum_le : (Cardinal.sum fun β : FirstUncountableOrdinal ↦ #{ξ : Ω₂ | b ξ = β}) ≤
          Cardinal.aleph.{1} 1 := by
        calc (Cardinal.sum fun β : FirstUncountableOrdinal ↦ #{ξ : Ω₂ | b ξ = β})
            ≤ Cardinal.sum (fun _ : FirstUncountableOrdinal ↦ Cardinal.aleph.{0} 1) :=
              Cardinal.sum_le_sum _ _ hfib_le
          _ = #FirstUncountableOrdinal * Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
              simp [Cardinal.sum_const]
          _ = Cardinal.aleph.{1} 1 * Cardinal.aleph.{1} 1 := by
              rw [hΩ₁_mk, Cardinal.lift_aleph, Ordinal.lift_one]
          _ = Cardinal.aleph.{1} 1 :=
              Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 1)
      have hcontr : Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 2) ≤ Cardinal.aleph.{1} 1 := by
        have h1 : Cardinal.lift.{1, 0} #(Set.univ : Set Ω₂) =
            Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 2) := by
          rw [Cardinal.mk_univ, hΩ₂_mk]
        exact h1 ▸ hle_sum.trans hsum_le
      rw [Cardinal.lift_aleph, Ordinal.lift_ofNat] at hcontr
      exact not_lt_of_ge hcontr (Cardinal.aleph_lt_aleph.mpr one_lt_two)
    obtain ⟨β₀, hE_unbdd⟩ := hex_β₀
    let E : Set Ω₂ := {ξ : Ω₂ | b ξ = β₀}
    have hE_gt : ∀ u : Ω₂, ∃ ξ ∈ E, u < ξ := by
      intro u
      have hnb : ¬ ∀ ξ ∈ E, ξ ≤ u := fun hub ↦ hE_unbdd ⟨u, hub⟩
      push Not at hnb
      obtain ⟨ξ, hξE, huξ⟩ := hnb
      exact ⟨ξ, hξE, huξ⟩
    let C : Ω₂ → Set Ω₂ := fun ξ₀ ↦ {η : Ω₂ | ∃ h : η ≤ ξ₀, xPt η ξ₀ ≤ β₀}
    have hC_count : ∀ ξ₀ : Ω₂, (C ξ₀).Countable := by
      intro ξ₀
      let g : ULift.{1, 0} (C ξ₀) → Set.Iic β₀ := fun η ↦
        ⟨f ξ₀ ⟨η.down.1, η.down.2.1⟩, by
          have hη_le := η.down.2.1
          have hη_val := η.down.2.2
          have heq : xPt η.down.1 ξ₀ = succOrd (f ξ₀ ⟨η.down.1, hη_le⟩) := by
            by_cases h : η.down.1 ≤ ξ₀
            · simp [xPt, h]
            · exact False.elim (h hη_le)
          rw [heq] at hη_val
          exact le_trans (le_of_lt (lt_succOrd _)) hη_val⟩
      have hinj : Function.Injective g := fun a b hab ↦ by
        have h1 := Subtype.mk.inj ((hf_inj ξ₀) (Subtype.mk.inj hab))
        exact ULift.ext (Subtype.ext h1)
      have hcnt_Iic : Countable (Set.Iic β₀) :=
        (countable_Iic_firstUncountableOrdinal β₀).to_subtype
      have hcnt_ulift : Countable (ULift.{1, 0} (C ξ₀)) := Function.Injective.countable hinj
      change Countable (C ξ₀)
      exact Function.Injective.countable
        (f := fun x : C ξ₀ ↦ (ULift.up x : ULift.{1, 0} (C ξ₀))) fun _ _ h ↦ ULift.up.inj h
    let P : X → Set Ω₂ := fun z ↦ {η₀ : Ω₂ | z ∈ closure (xPt '' Set.Iic η₀)}
    have hP_ne : ∀ z ∈ Astar, (P z).Nonempty := fun z hz ↦ by
      obtain ⟨_, ⟨η₀, rfl⟩, hz₀⟩ := hz
      exact ⟨η₀, hz₀⟩
    let ηMin : ∀ z ∈ Astar, Ω₂ := fun z hz ↦ WellFounded.min wellFounded_lt (P z) (hP_ne z hz)
    have hηMin_mem : ∀ (z : X) (hz : z ∈ Astar), ηMin z hz ∈ P z :=
      fun z hz ↦ WellFounded.min_mem wellFounded_lt (P z) (hP_ne z hz)
    have hηMin_not_lt : ∀ (z : X) (hz : z ∈ Astar) (η' : Ω₂), η' < ηMin z hz → η' ∉ P z :=
      fun z _ η' hlt hmem ↦ WellFounded.not_lt_min wellFounded_lt (P z) hmem hlt
    have hkey : ∀ (z : X) (hz : z ∈ Astar) (hzK : z ∈ K) (ξ₀ : Ω₂) (hξ₀ : ξ₀ ∈ E)
        (h_le : ηMin z hz ≤ ξ₀) (η' : Ω₂) (hη' : η' < ηMin z hz),
        ∃ η ∈ C ξ₀, η' < η ∧ η ≤ ηMin z hz := by
      intro z hz hzK ξ₀ hξ₀ h_le η' hη'
      have hsplit : xPt '' Set.Iic (ηMin z hz) ⊆
          xPt '' Set.Iic η' ∪ xPt '' Set.Ioc η' (ηMin z hz) := by
        rintro _ ⟨η, hη, rfl⟩
        rcases le_or_gt η η' with hle | hgt
        · exact Or.inl ⟨η, hle, rfl⟩
        · exact Or.inr ⟨η, ⟨hgt, hη⟩, rfl⟩
      have hcl_sub : closure (xPt '' Set.Iic (ηMin z hz)) ⊆
          closure (xPt '' Set.Iic η') ∪ closure (xPt '' Set.Ioc η' (ηMin z hz)) := by
        rw [← closure_union]
        exact closure_mono hsplit
      have hz_cl2 : z ∈ closure (xPt '' Set.Ioc η' (ηMin z hz)) := by
        rcases hcl_sub (hηMin_mem z hz) with h1 | h2
        · exact False.elim (hηMin_not_lt z hz η' hη' h1)
        · exact h2
      have hWo : IsOpen {w : X | w ξ₀ < succOrd β₀} :=
        isOpen_Iio.preimage (continuous_apply ξ₀)
      have hzW : z ∈ {w : X | w ξ₀ < succOrd β₀} := by
        change z ξ₀ < succOrd β₀
        rw [lt_succOrd_iff]
        exact hξ₀ ▸ hb ξ₀ z hzK
      obtain ⟨w, hwW, η, ⟨hη_gt, hη_le⟩, rfl⟩ :=
        mem_closure_iff_nhds.mp hz_cl2 _ (hWo.mem_nhds hzW)
      have hη_le_ξ₀ : η ≤ ξ₀ := hη_le.trans h_le
      have hη_val : xPt η ξ₀ ≤ β₀ := lt_succOrd_iff.mp hwW
      exact ⟨η, ⟨hη_le_ξ₀, hη_val⟩, hη_gt, hη_le⟩
    let TSet : Set Ω₂ := {u : Ω₂ | ∃ (z : X) (hz : z ∈ Astar) (hzK : z ∈ K), u = ηMin z hz}
    have hT_bdd : BddAbove TSet := by
      by_contra hnot
      have hex_gt : ∀ u : Ω₂, ∃ (z : X) (hz : z ∈ Astar) (hzK : z ∈ K), u < ηMin z hz := by
        intro u
        have hnb : ¬ ∀ v ∈ TSet, v ≤ u := fun hub ↦ hnot ⟨u, hub⟩
        push Not at hnb
        obtain ⟨v, ⟨z, hz, hzK, rfl⟩, huv⟩ := hnb
        exact ⟨z, hz, hzK, huv⟩
      have h_bdd_Iio : ∀ (α : FirstUncountableOrdinal) (g : Set.Iio α → Ω₂),
          BddAbove (Set.range g) := by
        intro α g
        refine bddAbove_of_mk_le_aleph_one (Set.range g) ?_
        have h1 : Cardinal.lift.{1, 0} #(Set.range g) ≤ #(Set.Iio α) := by
          simpa using (Cardinal.mk_range_le_lift (f := g))
        have hsub : Set.Iio α ⊆ Set.Iic α := fun _ h ↦ mem_Iic.mpr (le_of_lt h)
        have h2 : #(Set.Iio α) ≤ #(Set.Iic α) := Cardinal.mk_le_mk_of_subset hsub
        have h3 : #(Set.Iic α) ≤ Cardinal.aleph.{1} 1 :=
          (Cardinal.mk_le_aleph0_iff.mpr (countable_Iic_firstUncountableOrdinal α)).trans
            (Cardinal.aleph0_le_aleph 1)
        have hle1 : Cardinal.lift.{1, 0} #(Set.range g) ≤
            Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
          simpa using (h1.trans h2).trans h3
        exact Cardinal.lift_le.mp hle1
      let step : (α : FirstUncountableOrdinal) →
          ((β : FirstUncountableOrdinal) → β < α → Ω₂) → Ω₂ := fun α prev ↦
        let u := Classical.choose (h_bdd_Iio α (fun p : Set.Iio α ↦ prev p.1 p.2))
        let z := Classical.choose (hex_gt u)
        ηMin z (Classical.choose_spec (hex_gt u)).1
      let γ : FirstUncountableOrdinal → Ω₂ := WellFounded.fix wellFounded_lt step
      have hγ_spec : ∀ α : FirstUncountableOrdinal,
          ∃ (z : X) (hz : z ∈ Astar) (hzK : z ∈ K), γ α = ηMin z hz := by
        intro α
        have hfix : γ α = step α (fun β _ ↦ γ β) := WellFounded.fix_eq wellFounded_lt step α
        rw [hfix]
        dsimp only [step]
        let u := Classical.choose (h_bdd_Iio α (fun p : Set.Iio α ↦ γ p.1))
        obtain ⟨hz, hzK, _⟩ := Classical.choose_spec (hex_gt u)
        exact ⟨Classical.choose (hex_gt u), hz, hzK, rfl⟩
      have hγ_mono : StrictMono γ := by
        intro β α hlt
        have hfix : γ α = step α (fun δ _ ↦ γ δ) := WellFounded.fix_eq wellFounded_lt step α
        rw [hfix]
        dsimp only [step]
        let u := Classical.choose (h_bdd_Iio α (fun p : Set.Iio α ↦ γ p.1))
        have hu : u ∈ upperBounds (Set.range fun p : Set.Iio α ↦ γ p.1) :=
          Classical.choose_spec (h_bdd_Iio α (fun p : Set.Iio α ↦ γ p.1))
        have hβ_mem : γ β ∈ Set.range (fun p : Set.Iio α ↦ γ p.1) := ⟨⟨β, hlt⟩, rfl⟩
        have hgt := (Classical.choose_spec (hex_gt u)).2.2
        exact lt_of_le_of_lt (hu hβ_mem) hgt
      have hγ_bdd : BddAbove (Set.range γ) := by
        refine bddAbove_of_mk_le_aleph_one (Set.range γ) ?_
        have h1 : Cardinal.lift.{1, 0} #(Set.range γ) ≤ #FirstUncountableOrdinal := by
          simpa using (Cardinal.mk_range_le_lift (f := γ))
        have hle1 : Cardinal.lift.{1, 0} #(Set.range γ) ≤
            Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
          simpa [hΩ₁_mk] using h1
        exact Cardinal.lift_le.mp hle1
      obtain ⟨η_top, hη_top⟩ := hγ_bdd
      obtain ⟨ξ₀, hξ₀E, hξ₀_gt⟩ := hE_gt η_top
      have hex_in_C : ∀ α : FirstUncountableOrdinal,
          ∃ η ∈ C ξ₀, γ α < η ∧ η ≤ γ (succOrd α) := by
        intro α
        obtain ⟨z, hz, hzK, hγ_eq⟩ := hγ_spec (succOrd α)
        have h_le : ηMin z hz ≤ ξ₀ := by
          rw [← hγ_eq]
          exact le_of_lt (lt_of_le_of_lt (hη_top ⟨succOrd α, rfl⟩) hξ₀_gt)
        have hη' : γ α < ηMin z hz := by
          rw [← hγ_eq]
          exact hγ_mono (lt_succOrd α)
        obtain ⟨η, hηC, h1, h2⟩ := hkey z hz hzK ξ₀ hξ₀E h_le (γ α) hη'
        exact ⟨η, hηC, h1, hγ_eq ▸ h2⟩
      choose ηSeq hηSeqC hηSeq_gt hηSeq_le using hex_in_C
      have hηSeq_mono : StrictMono ηSeq := by
        intro α₁ α₂ hlt
        have hsucc_le : succOrd α₁ ≤ α₂ := by
          change Order.succ α₁.1 ≤ α₂.1
          exact Order.succ_le_of_lt hlt
        calc ηSeq α₁ ≤ γ (succOrd α₁) := hηSeq_le α₁
          _ ≤ γ α₂ := hγ_mono.monotone hsucc_le
          _ < ηSeq α₂ := hηSeq_gt α₂
      have hΩ₁_cnt : Countable FirstUncountableOrdinal := by
        have : Countable (C ξ₀) := (hC_count ξ₀).to_subtype
        exact Function.Injective.countable
          (f := fun α : FirstUncountableOrdinal ↦ (⟨ηSeq α, hηSeqC α⟩ : C ξ₀))
          fun α₁ α₂ h ↦ hηSeq_mono.injective (congrArg Subtype.val h)
      have hle_aleph0 : #FirstUncountableOrdinal ≤ Cardinal.aleph0.{1} :=
        Cardinal.mk_le_aleph0_iff.mpr hΩ₁_cnt
      rw [hΩ₁_mk] at hle_aleph0
      exact not_lt_of_ge hle_aleph0 (Cardinal.aleph0_lt_aleph.mpr zero_lt_one)
    obtain ⟨η_max, hη_max⟩ := hT_bdd
    have heq : Astar ∩ K = closure (xPt '' Set.Iic η_max) ∩ K := by
      ext z
      simp only [mem_inter_iff]
      refine ⟨fun ⟨hzA, hzK⟩ ↦ ⟨?_, hzK⟩,
        fun ⟨hz_cl, hzK⟩ ↦ ⟨mem_iUnion.mpr ⟨η_max, hz_cl⟩, hzK⟩⟩
      have hle_max : ηMin z hzA ≤ η_max := hη_max ⟨z, hzA, hzK, rfl⟩
      have hsub : xPt '' Set.Iic (ηMin z hzA) ⊆ xPt '' Set.Iic η_max :=
        Set.image_mono fun _ h ↦ le_trans h hle_max
      exact closure_mono hsub (hηMin_mem z hzA)
    rw [heq]
    exact isClosed_closure.inter hK.isClosed
  exact hz0_notA (hAstar_closed.closure_eq ▸ hz0_clA)

/-- **Remark (`rem:kR-1`) (i)**. The product space $X = \omega_1^{\aleph_2}$ is an
$\omega$-bounded $s_{\mathbb{R}}$-space that is not a $k$-space (`¬ CompactlyGeneratedSpace X`). -/
theorem rem_kR_1_i :
    let X := (Cardinal.aleph.{0} 2).out → FirstUncountableOrdinal
    OmegaBoundedSpace X ∧ IsSRSpace X ∧ ¬ CompactlyGeneratedSpace X := by
  have : OmegaBoundedSpace FirstUncountableOrdinal := omegaBoundedSpace_firstUncountableOrdinal
  exact ⟨omegaBoundedSpace_pi _ _, isSRSpace_pi_omega1_aleph_nat 2,
    not_compactlyGeneratedSpace_pi_omega1_aleph_two⟩

end OmegaOnePowerAlephTwo

/-! ### 2. Countable-Prefix Stabilization on $\omega_1$-Products -/

section OmegaOneStabilization

private lemma exists_nat_sequence_in_uncountable_firstUncountableOrdinal
    {S : Set FirstUncountableOrdinal} (hS : ¬ S.Countable) :
    ∃ αseq : ℕ → FirstUncountableOrdinal,
      StrictMono αseq ∧ ∀ k : ℕ, αseq k ∈ S := by
  classical
  let remSet : (k : ℕ) → (Fin k → FirstUncountableOrdinal) → Set FirstUncountableOrdinal :=
    fun k prev ↦ {α ∈ S | ∀ j : Fin k, prev j < α}
  have hrem_ne : ∀ (k : ℕ) (prev : Fin k → FirstUncountableOrdinal), (remSet k prev).Nonempty := by
    intro k prev
    let b : Ordinal.{0} := ⨆ j : Fin k, (prev j).1
    have hb_lt : b < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
      rw [Cardinal.ord_aleph]
      refine Ordinal.iSup_lt_omega_one fun j ↦ ?_
      rw [← Cardinal.ord_aleph]
      exact (prev j).2
    let b₀ : FirstUncountableOrdinal := ⟨b, hb_lt⟩
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : S ⊆ Set.Iic b₀ := by
      intro α hαS
      by_contra hnot_le
      have hgt : b₀ < α := not_le.mp hnot_le
      have hmem : α ∈ remSet k prev := by
        refine ⟨hαS, fun j ↦ lt_of_le_of_lt ?_ hgt⟩
        change (prev j).1 ≤ b
        exact le_ciSup Ordinal.bddAbove_of_small j
      rw [hemp] at hmem
      exact hmem
    exact hS ((countable_Iic_firstUncountableOrdinal b₀).mono hsub)
  let step : (k : ℕ) → (prev : Fin k → FirstUncountableOrdinal) →
      {a : FirstUncountableOrdinal // a ∈ remSet k prev} := fun k prev ↦
    ⟨WellFounded.min wellFounded_lt (remSet k prev) (hrem_ne k prev),
      WellFounded.min_mem wellFounded_lt (remSet k prev) (hrem_ne k prev)⟩
  let prefixSeq : (k : ℕ) → (Fin k → FirstUncountableOrdinal) := Nat.rec Fin.elim0
    (fun k prev ↦ Fin.snoc prev (step k prev).1)
  refine ⟨fun k ↦ (step k (prefixSeq k)).1, ?_, fun k ↦ (step k (prefixSeq k)).2.1⟩
  have hlt_step : ∀ (k : ℕ) (j : Fin k),
      prefixSeq k j < (step k (prefixSeq k)).1 := fun k j ↦ (step k (prefixSeq k)).2.2 j
  have hprefix_eq : ∀ (k : ℕ) (j : Fin k),
      prefixSeq k j = (step j.1 (prefixSeq j.1)).1 := by
    intro k
    induction k with
    | zero => intro j; exact Fin.elim0 j
    | succ k ih =>
      intro j
      refine Fin.lastCases ?_ ?_ j
      · simp [prefixSeq]
      · intro i
        simpa [prefixSeq] using ih i
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have h1 := hlt_step (k + 1) ⟨k, Nat.lt_succ_self k⟩
  rwa [hprefix_eq (k + 1) ⟨k, Nat.lt_succ_self k⟩] at h1

/-- Every sequentially continuous real-valued function on an $\omega_1$-indexed product
stabilizes after a countable initial segment. -/
theorem exists_trunc_eq_of_sContinuous {T : (Cardinal.aleph.{0} 1).out → Type*}
    [∀ i, TopologicalSpace (T i)] (base : ∀ i, T i)
    {s : (∀ i, T i) → ℝ} (hs_seq : SeqContinuous s) (u : ∀ i, T i) :
    ∃ α₀ : FirstUncountableOrdinal, ∀ α : FirstUncountableOrdinal, α₀ ≤ α →
      s (fun β ↦ if omegaOneEquivOrdinal β < α then u β else base β) = s u := by
  classical
  let X := ∀ i, T i
  let eΩ := omegaOneEquivOrdinal
  let trunc : FirstUncountableOrdinal → X → X :=
    fun α w β ↦ if eΩ β < α then w β else base β
  have hstab : ∀ w : X, ∃ α₀ : FirstUncountableOrdinal,
      ∀ α : FirstUncountableOrdinal, α₀ ≤ α → s (trunc α w) = s (trunc α₀ w) := by
    intro w
    by_contra hnot
    push Not at hnot
    have hex_pair : ∀ β : FirstUncountableOrdinal,
        ∃ (α₁ α₂ : FirstUncountableOrdinal) (m : ℕ),
          β < α₁ ∧ α₁ < α₂ ∧
          (1 : ℝ) / ((m : ℝ) + 1) ≤ |s (trunc α₁ w) - s (trunc α₂ w)| := by
      intro β
      obtain ⟨γ, hβγ, hne⟩ := hnot (succOrd β)
      have hlt1 : β < succOrd β := lt_succOrd β
      have hlt2 : succOrd β < γ := lt_of_le_of_ne hβγ (fun h ↦ hne (h ▸ rfl))
      have hpos : 0 < |s (trunc (succOrd β) w) - s (trunc γ w)| :=
        abs_pos.mpr (sub_ne_zero.mpr hne.symm)
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / |s (trunc (succOrd β) w) - s (trunc γ w)|)
      refine ⟨succOrd β, γ, m, hlt1, hlt2, ?_⟩
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h1 : 1 < (m : ℝ) * |s (trunc (succOrd β) w) - s (trunc γ w)| :=
        (div_lt_iff₀ hpos).mp hm
      exact (div_le_iff₀ hm_pos).mpr (by nlinarith)
    choose αp βp mp hβ_lt_α hα_lt_β hgap using hex_pair
    have hex_m₀ : ∃ m₀ : ℕ, ¬ {β : FirstUncountableOrdinal | mp β = m₀}.Countable := by
      by_contra hall_cnt
      push Not at hall_cnt
      have huniv : (Set.univ : Set FirstUncountableOrdinal) =
          ⋃ m₀ : ℕ, {β : FirstUncountableOrdinal | mp β = m₀} := by
        ext β; simp
      have hcnt : (Set.univ : Set FirstUncountableOrdinal).Countable := by
        rw [huniv]; exact countable_iUnion hall_cnt
      have hle : #FirstUncountableOrdinal ≤ Cardinal.aleph0.{1} := by
        have h1 : #(Set.univ : Set FirstUncountableOrdinal) = #FirstUncountableOrdinal :=
          Cardinal.mk_univ
        rw [← h1]; exact Cardinal.mk_le_aleph0_iff.mpr hcnt
      have hmk : #FirstUncountableOrdinal = Cardinal.aleph.{1} 1 := by
        change #(Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord) = Cardinal.aleph.{1} 1
        rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord, Cardinal.lift_aleph, Ordinal.lift_one]
      rw [hmk] at hle
      exact not_lt_of_ge hle (Cardinal.aleph0_lt_aleph.mpr zero_lt_one)
    obtain ⟨m₀, hSm₀⟩ := hex_m₀
    let stepNext : FirstUncountableOrdinal → FirstUncountableOrdinal := fun cur ↦
      let S_above := {β : FirstUncountableOrdinal | mp β = m₀ ∧ cur < β}
      have hne : S_above.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hsub : {β : FirstUncountableOrdinal | mp β = m₀} ⊆ Set.Iic cur := by
          intro β hβ
          by_contra hnot_le
          have hmem : β ∈ S_above := ⟨hβ, not_le.mp hnot_le⟩
          rw [hemp] at hmem
          exact hmem
        exact hSm₀ ((countable_Iic_firstUncountableOrdinal cur).mono hsub)
      WellFounded.min wellFounded_lt S_above hne
    have hstep_spec : ∀ cur : FirstUncountableOrdinal,
        mp (stepNext cur) = m₀ ∧ cur < stepNext cur := fun cur ↦
      WellFounded.min_mem wellFounded_lt {β : FirstUncountableOrdinal | mp β = m₀ ∧ cur < β} _
    let seed : ℕ → FirstUncountableOrdinal := Nat.rec zeroOrd fun _ cur ↦ βp (stepNext cur)
    let aseq : ℕ → FirstUncountableOrdinal := fun k ↦ αp (stepNext (seed k))
    let bseq : ℕ → FirstUncountableOrdinal := fun k ↦ βp (stepNext (seed k))
    have hseed_lt : ∀ k : ℕ, seed k < aseq k ∧ aseq k < bseq k ∧ bseq k = seed (k + 1) := by
      intro k
      refine ⟨lt_trans (hstep_spec (seed k)).2 (hβ_lt_α _), hα_lt_β _, rfl⟩
    have ha_strict : StrictMono aseq := strictMono_nat_of_lt_succ fun k ↦
      (hseed_lt k).2.1.trans ((hseed_lt k).2.2 ▸ (hseed_lt (k + 1)).1)
    have hb_strict : StrictMono bseq := strictMono_nat_of_lt_succ fun k ↦
      ((hseed_lt k).2.2 ▸ (hseed_lt (k + 1)).1).trans (hseed_lt (k + 1)).2.1
    let ba : Ordinal.{0} := ⨆ k : ℕ, (aseq k).1
    have hba_lt : ba < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
      rw [Cardinal.ord_aleph]
      refine Ordinal.iSup_lt_omega_one fun k ↦ ?_
      rw [← Cardinal.ord_aleph]
      exact (aseq k).2
    let bb : Ordinal.{0} := ⨆ k : ℕ, (bseq k).1
    have hbb_lt : bb < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
      rw [Cardinal.ord_aleph]
      refine Ordinal.iSup_lt_omega_one fun k ↦ ?_
      rw [← Cardinal.ord_aleph]
      exact (bseq k).2
    have hba_eq_bb : ba = bb := by
      refine le_antisymm ?_ ?_
      · refine ciSup_le fun k ↦ ?_
        exact le_trans (le_of_lt (hseed_lt k).2.1) (le_ciSup Ordinal.bddAbove_of_small k)
      · refine ciSup_le fun k ↦ ?_
        have hlt : bseq k < aseq (k + 1) := (hseed_lt k).2.2 ▸ (hseed_lt (k + 1)).1
        exact le_trans hlt.le (le_ciSup Ordinal.bddAbove_of_small (k + 1))
    let γ_sup : FirstUncountableOrdinal := ⟨ba, hba_lt⟩
    have hlt_a : ∀ δ : FirstUncountableOrdinal, δ < γ_sup ↔ ∃ k : ℕ, δ < aseq k := by
      intro δ
      change δ.1 < ba ↔ ∃ k : ℕ, δ.1 < (aseq k).1
      refine ⟨fun hlt ↦ ?_, fun ⟨k, hk⟩ ↦ lt_of_lt_of_le hk (le_ciSup Ordinal.bddAbove_of_small k)⟩
      by_contra hnot_ex
      push Not at hnot_ex
      exact not_lt_of_ge (ciSup_le hnot_ex) hlt
    have hlt_b : ∀ δ : FirstUncountableOrdinal, δ < γ_sup ↔ ∃ k : ℕ, δ < bseq k := by
      intro δ
      change δ.1 < ba ↔ ∃ k : ℕ, δ.1 < (bseq k).1
      rw [hba_eq_bb]
      refine ⟨fun hlt ↦ ?_, fun ⟨k, hk⟩ ↦ lt_of_lt_of_le hk (le_ciSup Ordinal.bddAbove_of_small k)⟩
      by_contra hnot_ex
      push Not at hnot_ex
      exact not_lt_of_ge (ciSup_le hnot_ex) hlt
    have htend_a : Tendsto (fun k : ℕ ↦ trunc (aseq k) w) atTop (𝓝 (trunc γ_sup w)) := by
      refine tendsto_pi_nhds.mpr fun β ↦ ?_
      by_cases hβ : eΩ β < γ_sup
      · obtain ⟨k₀, hk₀⟩ := (hlt_a (eΩ β)).mp hβ
        have htr : trunc γ_sup w β = w β := ite_eq_left_iff.mpr fun h ↦ False.elim (h hβ)
        rw [htr]
        refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩)
        exact ite_eq_left_iff.mpr fun h ↦
          False.elim (h (lt_of_lt_of_le hk₀ (ha_strict.monotone hk)))
      · have htr : trunc γ_sup w β = base β := ite_eq_right_iff.mpr fun h ↦ False.elim (hβ h)
        rw [htr]
        refine tendsto_nhds_of_eventually_eq (Filter.Eventually.of_forall fun k ↦ ?_)
        exact ite_eq_right_iff.mpr fun hk ↦ False.elim (hβ ((hlt_a (eΩ β)).mpr ⟨k, hk⟩))
    have htend_b : Tendsto (fun k : ℕ ↦ trunc (bseq k) w) atTop (𝓝 (trunc γ_sup w)) := by
      refine tendsto_pi_nhds.mpr fun β ↦ ?_
      by_cases hβ : eΩ β < γ_sup
      · obtain ⟨k₀, hk₀⟩ := (hlt_b (eΩ β)).mp hβ
        have htr : trunc γ_sup w β = w β := ite_eq_left_iff.mpr fun h ↦ False.elim (h hβ)
        rw [htr]
        refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩)
        exact ite_eq_left_iff.mpr fun h ↦
          False.elim (h (lt_of_lt_of_le hk₀ (hb_strict.monotone hk)))
      · have htr : trunc γ_sup w β = base β := ite_eq_right_iff.mpr fun h ↦ False.elim (hβ h)
        rw [htr]
        refine tendsto_nhds_of_eventually_eq (Filter.Eventually.of_forall fun k ↦ ?_)
        exact ite_eq_right_iff.mpr fun hk ↦ False.elim (hβ ((hlt_b (eΩ β)).mpr ⟨k, hk⟩))
    let ε : ℝ := (1 : ℝ) / ((m₀ : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨ka, hka⟩ := Metric.tendsto_atTop.mp (hs_seq htend_a) (ε / 2) (half_pos hε)
    obtain ⟨kb, hkb⟩ := Metric.tendsto_atTop.mp (hs_seq htend_b) (ε / 2) (half_pos hε)
    let k := max ka kb
    have ha_dist : |s (trunc (aseq k) w) - s (trunc γ_sup w)| < ε / 2 :=
      Real.dist_eq _ _ ▸ hka k (le_max_left _ _)
    have hb_dist : |s (trunc (bseq k) w) - s (trunc γ_sup w)| < ε / 2 :=
      Real.dist_eq _ _ ▸ hkb k (le_max_right _ _)
    have hgap_k : ε ≤ |s (trunc (aseq k) w) - s (trunc (bseq k) w)| := by
      have hm_eq := (hstep_spec (seed k)).1
      simpa [ε, aseq, bseq, hm_eq] using hgap (stepNext (seed k))
    have htri : |s (trunc (aseq k) w) - s (trunc (bseq k) w)| ≤
        |s (trunc (aseq k) w) - s (trunc γ_sup w)| +
          |s (trunc (bseq k) w) - s (trunc γ_sup w)| := by
      rw [abs_sub_comm (s (trunc (bseq k) w))]
      exact abs_sub_le _ _ _
    linarith
  let g : X → ℝ := fun w ↦ s (trunc (hstab w).choose w)
  have hg_spec : ∀ (w : X) (α : FirstUncountableOrdinal),
      (hstab w).choose ≤ α → s (trunc α w) = g w :=
    fun w α hα ↦ (hstab w).choose_spec α hα
  have hg_trunc : ∀ (α : FirstUncountableOrdinal) (w : X), g (trunc α w) = s (trunc α w) := by
    intro α w
    let β := max α (hstab (trunc α w)).choose
    have htr : trunc β (trunc α w) = trunc α w := by
      ext γ
      by_cases hγα : eΩ γ < α
      · have hγβ : eΩ γ < β := lt_of_lt_of_le hγα (le_max_left _ _)
        simp [trunc, hγα, hγβ]
      · simp [trunc, hγα]
    rw [← hg_spec (trunc α w) β (le_max_right _ _)]
    congr 1
  have htrunc_cont : ∀ α : FirstUncountableOrdinal, Continuous (trunc α) := fun α ↦
    continuous_pi fun β ↦ by
      by_cases hβ : eΩ β < α
      · have heq : (fun w : X ↦ trunc α w β) = fun w ↦ w β :=
          funext fun w ↦ by simp [trunc, hβ]
        rw [heq]; exact continuous_apply β
      · have heq : (fun w : X ↦ trunc α w β) = fun _ ↦ base β :=
          funext fun w ↦ by simp [trunc, hβ]
        rw [heq]; exact continuous_const
  have hg_seq : SeqContinuous g := by
    intro w x hwx
    let αseq : ℕ → FirstUncountableOrdinal :=
      Nat.rec (hstab x).choose fun m _ ↦ (hstab (w m)).choose
    let b : Ordinal.{0} := ⨆ m : ℕ, (αseq m).1
    have hb_lt : b < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
      rw [Cardinal.ord_aleph]
      refine Ordinal.iSup_lt_omega_one fun m ↦ ?_
      rw [← Cardinal.ord_aleph]
      exact (αseq m).2
    let αStar : FirstUncountableOrdinal := ⟨b, hb_lt⟩
    have hαStar : ∀ m : ℕ, αseq m ≤ αStar := fun m ↦ le_ciSup Ordinal.bddAbove_of_small m
    have hgx : g x = (s ∘ trunc αStar) x := (hg_spec x αStar (hαStar 0)).symm
    have hgw : ∀ m : ℕ, g (w m) = (s ∘ trunc αStar) (w m) :=
      fun m ↦ (hg_spec (w m) αStar (hαStar (m + 1))).symm
    have heq_fn : g ∘ w = (s ∘ trunc αStar) ∘ w := funext hgw
    rw [heq_fn, hgx]
    exact hs_seq ((htrunc_cont αStar).continuousAt.tendsto.comp hwx)
  let h : X → ℝ := fun w ↦ s w - g w
  have hh_seq : SeqContinuous h := fun w x hwx ↦ (hs_seq hwx).sub (hg_seq hwx)
  have hh_trunc : ∀ (α : FirstUncountableOrdinal) (w : X), h (trunc α w) = 0 := by
    intro α w
    dsimp [h]
    rw [hg_trunc α w, sub_self]
  have hex_surj : ∀ β : FirstUncountableOrdinal,
      ∃ φ : ℕ → FirstUncountableOrdinal, Set.Iic β ⊆ Set.range φ := by
    intro β
    have hcnt : Countable (Set.Iic β) := countable_Iic_firstUncountableOrdinal β
    obtain ⟨φ, hφ⟩ := exists_surjective_nat (Set.Iic β)
    refine ⟨fun n ↦ (φ n).1, fun γ hγ ↦ ?_⟩
    obtain ⟨z, hz⟩ := hφ ⟨γ, hγ⟩
    exact ⟨z, congrArg Subtype.val hz⟩
  choose φ hφ using hex_surj
  let M : ℕ → FirstUncountableOrdinal → Set FirstUncountableOrdinal := fun ξ α ↦
    {β : FirstUncountableOrdinal | α ≤ β ∧ φ β ξ = α ∧ ∀ ξ' : ℕ, φ β ξ' = α → ξ ≤ ξ'}
  have hM_disj : ∀ {ξ₁ ξ₂ : ℕ} {α : FirstUncountableOrdinal},
      ξ₁ ≠ ξ₂ → Disjoint (M ξ₁ α) (M ξ₂ α) := by
    intro ξ₁ ξ₂ α hne
    rw [Set.disjoint_left]
    intro β h1 h2
    exact hne (le_antisymm (h1.2.2 ξ₂ h2.2.1) (h2.2.2 ξ₁ h1.2.1))
  have hM_union : ∀ α : FirstUncountableOrdinal, (⋃ ξ : ℕ, M ξ α) = Set.Ici α := by
    intro α
    ext β
    simp only [mem_iUnion, mem_Ici, M, Set.mem_ofPred_eq]
    refine ⟨by rintro ⟨ξ, hle, _, _⟩; exact hle, fun hle ↦ ?_⟩
    obtain ⟨ξ₀, hξ₀⟩ := hφ β hle
    let S : Set ℕ := {ξ : ℕ | φ β ξ = α}
    have hSne : S.Nonempty := ⟨ξ₀, hξ₀⟩
    let ξ_min := WellFounded.min wellFounded_lt S hSne
    refine ⟨ξ_min, hle, WellFounded.min_mem wellFounded_lt S hSne, fun ξ' hξ' ↦ ?_⟩
    exact le_of_not_gt (WellFounded.not_lt_min wellFounded_lt S hξ')
  have hu_eq : h u = 0 := by
    let Bad : Finset ℕ → ℕ → Set FirstUncountableOrdinal := fun F m ↦
      {α : FirstUncountableOrdinal | (1 : ℝ) / ((m : ℝ) + 1) ≤
        |h (fun β ↦ if eΩ β < α ∨ eΩ β ∈ ⋃ ξ ∈ F, M ξ α then u β else base β)|}
    have hBad_cnt : ∀ (F : Finset ℕ) (m : ℕ), (Bad F m).Countable := by
      intro F m
      by_contra hunc
      obtain ⟨αseq, hα_strict, hα_mem⟩ :=
        exists_nat_sequence_in_uncountable_firstUncountableOrdinal hunc
      let b : Ordinal.{0} := ⨆ k : ℕ, (αseq k).1
      have hb_lt : b < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
        rw [Cardinal.ord_aleph]
        refine Ordinal.iSup_lt_omega_one fun k ↦ ?_
        rw [← Cardinal.ord_aleph]
        exact (αseq k).2
      let α_sup : FirstUncountableOrdinal := ⟨b, hb_lt⟩
      have hlt_sup : ∀ γ : FirstUncountableOrdinal, γ < α_sup ↔ ∃ k : ℕ, γ < αseq k := by
        intro γ
        change γ.1 < b ↔ ∃ k : ℕ, γ.1 < (αseq k).1
        refine ⟨fun hlt ↦ ?_,
          fun ⟨k, hk⟩ ↦ lt_of_lt_of_le hk (le_ciSup Ordinal.bddAbove_of_small k)⟩
        by_contra hnot_ex
        push Not at hnot_ex
        exact not_lt_of_ge (ciSup_le hnot_ex) hlt
      let w : ℕ → X := fun k β ↦
        if eΩ β < αseq k ∨ eΩ β ∈ ⋃ ξ ∈ F, M ξ (αseq k) then u β else base β
      have htend : Tendsto w atTop (𝓝 (trunc α_sup u)) := by
        refine tendsto_pi_nhds.mpr fun β ↦ ?_
        by_cases hβsup : eΩ β < α_sup
        · obtain ⟨k₀, hk₀⟩ := (hlt_sup (eΩ β)).mp hβsup
          have htr : trunc α_sup u β = u β := ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hβsup)
          rw [htr]
          refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩)
          exact ite_eq_left_iff.mpr fun hnot ↦
            False.elim (hnot (Or.inl (lt_of_lt_of_le hk₀ (hα_strict.monotone hk))))
        · have htr : trunc α_sup u β = base β :=
            ite_eq_right_iff.mpr fun hlt ↦ False.elim (hβsup hlt)
          rw [htr]
          let Sβ : Finset FirstUncountableOrdinal := F.image (φ (eΩ β))
          have hpre : {k : ℕ | αseq k ∈ (Sβ : Set FirstUncountableOrdinal)}.Finite :=
            Sβ.finite_toSet.preimage fun a _ b _ hab ↦ hα_strict.injective hab
          let N := sSup {k : ℕ | αseq k ∈ (Sβ : Set FirstUncountableOrdinal)} + 1
          refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
          refine ite_eq_right_iff.mpr fun hor ↦ ?_
          rcases hor with hlt | hmem
          · exact False.elim (hβsup ((hlt_sup (eΩ β)).mpr ⟨k, hlt⟩))
          · simp only [mem_iUnion, M, Set.mem_ofPred_eq] at hmem
            obtain ⟨ξ, hξF, _, hφξ, _⟩ := hmem
            have hmemS : αseq k ∈ (Sβ : Set FirstUncountableOrdinal) :=
              Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨ξ, hξF, hφξ⟩)
            have hleN : k ≤ sSup {k : ℕ | αseq k ∈ (Sβ : Set FirstUncountableOrdinal)} :=
              le_csSup hpre.bddAbove hmemS
            exact False.elim (Nat.not_lt_of_ge hleN (Nat.lt_of_succ_le hk))
      have hlim := hh_seq htend
      rw [hh_trunc α_sup u] at hlim
      let ε : ℝ := (1 : ℝ) / ((m : ℝ) + 1)
      have hε : 0 < ε := by positivity
      obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hlim ε hε
      have hk0 := hk k le_rfl
      rw [Real.dist_eq, sub_zero] at hk0
      exact not_lt_of_ge (hα_mem k) hk0
    let AllBad : Set FirstUncountableOrdinal := ⋃ p : Finset ℕ × ℕ, Bad p.1 p.2
    have hAllBad_cnt : AllBad.Countable :=
      countable_iUnion fun p ↦ hBad_cnt p.1 p.2
    have hex_notMem : ∃ αStar : FirstUncountableOrdinal, αStar ∉ AllBad := by
      by_contra hall
      push Not at hall
      have h_eq : AllBad = Set.univ := eq_univ_iff_forall.mpr hall
      have hle : #FirstUncountableOrdinal ≤ Cardinal.aleph0.{1} := by
        have h1 : #(Set.univ : Set FirstUncountableOrdinal) = #FirstUncountableOrdinal :=
          Cardinal.mk_univ
        rw [← h1, ← h_eq]
        exact Cardinal.mk_le_aleph0_iff.mpr hAllBad_cnt
      have hmk : #FirstUncountableOrdinal = Cardinal.aleph.{1} 1 := by
        change #(Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord) = Cardinal.aleph.{1} 1
        rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord, Cardinal.lift_aleph, Ordinal.lift_one]
      rw [hmk] at hle
      exact not_lt_of_ge hle (Cardinal.aleph0_lt_aleph.mpr zero_lt_one)
    obtain ⟨αStar, hαStar⟩ := hex_notMem
    have hnot_bad : ∀ (F : Finset ℕ) (m : ℕ), αStar ∉ Bad F m :=
      fun F m hm ↦ hαStar (mem_iUnion.mpr ⟨(F, m), hm⟩)
    let Ψ : (ℕ → Bool) → X := fun c β ↦
      if eΩ β < αStar then u β
      else if hex : ∃ ξ : ℕ, eΩ β ∈ M ξ αStar then
        if c (Classical.choose hex) then u β else base β
      else base β
    have hΨ_cont : Continuous Ψ := by
      refine continuous_pi fun β ↦ ?_
      by_cases hβα : eΩ β < αStar
      · have heq : (fun c : ℕ → Bool ↦ Ψ c β) = fun _ ↦ u β := funext fun c ↦ by simp [Ψ, hβα]
        rw [heq]; exact continuous_const
      · by_cases hex : ∃ ξ : ℕ, eΩ β ∈ M ξ αStar
        · have heq : (fun c : ℕ → Bool ↦ Ψ c β) =
              fun c ↦ if c (Classical.choose hex) then u β else base β :=
            funext fun c ↦ by simp [Ψ, hβα, hex]
          rw [heq]
          exact (continuous_of_discreteTopology
            (f := fun b : Bool ↦ if b then u β else base β)).comp
            (continuous_apply (Classical.choose hex))
        · have heq : (fun c : ℕ → Bool ↦ Ψ c β) = fun _ ↦ base β :=
            funext fun c ↦ by simp [Ψ, hβα, hex]
          rw [heq]; exact continuous_const
    have hhΨ_cont : Continuous (h ∘ Ψ) :=
      SeqContinuous.continuous fun s c hsc ↦ hh_seq (hΨ_cont.continuousAt.tendsto.comp hsc)
    have hΨ_fin : ∀ F : Finset ℕ,
        Ψ (fun ξ : ℕ ↦ decide (ξ ∈ F)) =
          fun β : (Cardinal.aleph.{0} 1).out ↦
            if eΩ β < αStar ∨ eΩ β ∈ ⋃ ξ ∈ F, M ξ αStar then u β else base β := by
      intro F
      ext β
      by_cases hβα : eΩ β < αStar
      · simp [Ψ, hβα]
      · by_cases hex : ∃ ξ : ℕ, eΩ β ∈ M ξ αStar
        · have hch_mem : eΩ β ∈ M (Classical.choose hex) αStar := Classical.choose_spec hex
          by_cases hmemF : eΩ β ∈ ⋃ ξ ∈ F, M ξ αStar
          · simp only [mem_iUnion] at hmemF
            obtain ⟨ξ, hξF, hβξ⟩ := hmemF
            have hξeq : Classical.choose hex = ξ := by
              by_contra hne
              exact Set.disjoint_left.mp (hM_disj hne) hch_mem hβξ
            have hdec : decide (Classical.choose hex ∈ F) = true := decide_eq_true (hξeq ▸ hξF)
            have hmem' : eΩ β ∈ ⋃ ξ ∈ F, M ξ αStar :=
              mem_iUnion.mpr ⟨ξ, mem_iUnion.mpr ⟨hξF, hβξ⟩⟩
            simp [Ψ, hβα, hex, hdec, hmem']
          · have hnotF : Classical.choose hex ∉ F := fun hchF ↦
              hmemF (mem_iUnion.mpr ⟨Classical.choose hex, mem_iUnion.mpr ⟨hchF, hch_mem⟩⟩)
            have hdec : decide (Classical.choose hex ∈ F) = false := decide_eq_false hnotF
            simp [Ψ, hβα, hex, hdec, hmemF]
        · have hnotF : eΩ β ∉ ⋃ ξ ∈ F, M ξ αStar := by
            simp only [mem_iUnion, not_exists]
            intro ξ _ hβξ
            exact hex ⟨ξ, hβξ⟩
          simp [Ψ, hβα, hex, hnotF]
    have hfin_zero (F : Finset ℕ) : (h ∘ Ψ) (fun ξ : ℕ ↦ decide (ξ ∈ F)) = 0 := by
      rw [Function.comp_apply, hΨ_fin F]
      refine eq_of_abs_sub_lt_all fun ε hε ↦ ?_
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hnb := hnot_bad F m
      simp only [Bad, Set.mem_ofPred_eq, not_le, sub_zero] at hnb ⊢
      have h1e : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
      exact hnb.trans ((div_lt_iff₀ hm_pos).mpr (by nlinarith))
    have hΨ_true : Ψ (fun _ : ℕ ↦ true) = u := by
      ext β
      by_cases hβα : eΩ β < αStar
      · simp [Ψ, hβα]
      · have hex : ∃ ξ : ℕ, eΩ β ∈ M ξ αStar :=
          mem_iUnion.mp ((hM_union αStar).symm ▸ le_of_not_gt hβα)
        simp [Ψ, hβα, hex]
    rw [← hΨ_true]
    refine eq_of_abs_sub_lt_all fun ε hε ↦ ?_
    change |(h ∘ Ψ) (fun _ : ℕ ↦ true) - 0| < ε
    rw [sub_zero]
    have hAt := Metric.continuousAt_iff'.mp (hhΨ_cont.continuousAt (x := fun _ : ℕ ↦ true)) ε hε
    rw [nhds_pi] at hAt
    change {x | _} ∈ Filter.pi _ at hAt
    rw [Filter.mem_pi] at hAt
    obtain ⟨S, hSfin, t, htopen, hSt⟩ := hAt
    let F : Finset ℕ := hSfin.toFinset
    let cF : ℕ → Bool := fun ξ ↦ decide (ξ ∈ F)
    have hcF : cF ∈ S.pi t := fun ξ hξS ↦ by
      have hcFξ : cF ξ = true := decide_eq_true (hSfin.mem_toFinset.mpr hξS)
      simpa [hcFξ] using mem_of_mem_nhds (htopen ξ)
    have hdist : dist ((h ∘ Ψ) cF) ((h ∘ Ψ) fun _ : ℕ ↦ true) < ε := hSt hcF
    rwa [Real.dist_eq, hfin_zero F, zero_sub, abs_neg] at hdist
  refine ⟨(hstab u).choose, fun α hα ↦ ?_⟩
  have h1 : s u = g u := sub_eq_zero.mp hu_eq
  exact (hg_spec u α hα).trans h1.symm

end OmegaOneStabilization

end Papers.arxiv_2507_09670
