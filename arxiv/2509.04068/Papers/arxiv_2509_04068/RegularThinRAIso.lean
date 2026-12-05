module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Muzychuk, Christian Pech, Andrew
   Woldar, "Classification of thin Jordan schemes", arXiv:2509.04068,
   https://arxiv.org/abs/2509.04068, DOI: https://doi.org/10.5802/alco.489. Original paper
   copyright (c) 2026 Mikhail Muzychuk, Christian Pech, Andrew Woldar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Algebra.Loop.Basic
public import PaperLib.Algebra.Loop.CheinDecomposition
public import PaperLib.Algebra.Loop.CheinLoop
public import PaperLib.Algebra.Loop.CheinRALoop
public import PaperLib.Algebra.Loop.HalfHom
public import PaperLib.Algebra.Loop.MoufangAssociativity
public import PaperLib.Algebra.Loop.RingAlternative
public import Papers.arxiv_2509_04068.RegularThinCheinProj
public import Mathlib.Data.ZMod.Basic

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.Tactic.FinCases

/-!
# Section 3.2.2 (Helper): Basis Splitting and Half-Isomorphism Rigidity for RA-Loops

Constructive $V_4$-splitting inside a Chein loop (`cheinLoop_basis_split`) and proof that any
half-isomorphism between RA-loops implies the existence of a multiplicative isomorphism
(`halfMulEquiv_raLoop_exists_mulEquiv`, used in Proposition L736).
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2509_04068

section HalfIsoRigidity

/-- Closed `ZMod 2 × ZMod 2 × ZMod 2` closure under the 4-element subspace `{0, u, v, u + v}`. -/
private lemma zmod2_three_pair_add_mem (u v x y : ZMod 2 × ZMod 2 × ZMod 2)
    (hx : x ∈ ({0, u, v, u + v} : Set _)) (hy : y ∈ ({0, u, v, u + v} : Set _)) :
    x + y ∈ ({0, u, v, u + v} : Set _) := by
  have h2 := zmod2_three_add_self
  have hL := zmod2_three_add_cancel_left
  have hR := zmod2_three_add_cancel_right
  have hc : ∀ z₁ z₂ : ZMod 2 × ZMod 2 × ZMod 2, z₁ + z₂ = z₂ + z₁ := add_comm
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · rw [zero_add]; exact Or.inl rfl
  · rw [zero_add]; exact Or.inr (Or.inl rfl)
  · rw [zero_add]; exact Or.inr (Or.inr (Or.inl rfl))
  · rw [zero_add]; exact Or.inr (Or.inr (Or.inr rfl))
  · rw [add_zero]; exact Or.inr (Or.inl rfl)
  · rw [h2]; exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr rfl))
  · rw [hL]; exact Or.inr (Or.inr (Or.inl rfl))
  · rw [add_zero]; exact Or.inr (Or.inr (Or.inl rfl))
  · rw [hc]; exact Or.inr (Or.inr (Or.inr rfl))
  · rw [h2]; exact Or.inl rfl
  · rw [add_left_comm, h2, add_zero]; exact Or.inr (Or.inl rfl)
  · rw [add_zero]; exact Or.inr (Or.inr (Or.inr rfl))
  · rw [add_right_comm, h2, zero_add]; exact Or.inr (Or.inr (Or.inl rfl))
  · rw [hR]; exact Or.inr (Or.inl rfl)
  · rw [h2]; exact Or.inl rfl

private lemma cheinProj_ldiv {H : Type*} [Group H] {hVH : Loop.IsKleinFourCentralQuotient H}
    {h₀ : H} (hh₀ : h₀ ∈ Subgroup.center H)
    (qH : H ⧸ Subgroup.center H ≃* Multiplicative (ZMod 2 × ZMod 2))
    (x y : Loop.CheinLoop H hVH h₀) :
    cheinProj hVH qH (Quasigroup.ldiv x y) = cheinProj hVH qH x + cheinProj hVH qH y := by
  have hpm := congrArg (cheinProj hVH qH) (Quasigroup.mul_ldiv_cancel x y)
  rw [cheinProj_mul hh₀] at hpm
  calc cheinProj hVH qH (Quasigroup.ldiv x y)
      = cheinProj hVH qH x + (cheinProj hVH qH x + cheinProj hVH qH (Quasigroup.ldiv x y)) :=
        (zmod2_three_add_cancel_left _ _).symm
    _ = cheinProj hVH qH x + cheinProj hVH qH y := by rw [hpm]

private lemma cheinProj_rdiv {H : Type*} [Group H] {hVH : Loop.IsKleinFourCentralQuotient H}
    {h₀ : H} (hh₀ : h₀ ∈ Subgroup.center H)
    (qH : H ⧸ Subgroup.center H ≃* Multiplicative (ZMod 2 × ZMod 2))
    (x y : Loop.CheinLoop H hVH h₀) :
    cheinProj hVH qH (Quasigroup.rdiv x y) = cheinProj hVH qH x + cheinProj hVH qH y := by
  have hpm := congrArg (cheinProj hVH qH) (Quasigroup.rdiv_mul_cancel x y)
  rw [cheinProj_mul hh₀] at hpm
  calc cheinProj hVH qH (Quasigroup.rdiv x y)
      = (cheinProj hVH qH (Quasigroup.rdiv x y) + cheinProj hVH qH y) + cheinProj hVH qH y :=
        (zmod2_three_add_cancel_right _ _).symm
    _ = cheinProj hVH qH x + cheinProj hVH qH y := by rw [hpm]

private lemma cheinProj_pair_isSubloop_and_assoc {H : Type*} [Group H]
    {hVH : Loop.IsKleinFourCentralQuotient H} {h₀ : H} (hh₀ : h₀ ∈ Subgroup.center H)
    (qH : H ⧸ Subgroup.center H ≃* Multiplicative (ZMod 2 × ZMod 2))
    (p q : Loop.CheinLoop H hVH h₀) :
    let C := Loop.CheinLoop H hVH h₀
    let W : Set C := {x : C | cheinProj hVH qH x ∈
      ({0, cheinProj hVH qH p, cheinProj hVH qH q, cheinProj hVH qH p + cheinProj hVH qH q} :
        Set _)}
    Loop.IsSubloop W ∧
      (∀ x y z : C, x ∈ W → y ∈ W → z ∈ W → (x * y) * z = x * (y * z)) := by
  intro C W
  have hRA : Loop.IsRALoop C := Loop.CheinLoop.isRALoop hh₀
  have hM : Loop.IsMoufang C := hRA.isMoufang
  let V : Set (ZMod 2 × ZMod 2 × ZMod 2) :=
    {0, cheinProj hVH qH p, cheinProj hVH qH q, cheinProj hVH qH p + cheinProj hVH qH q}
  have hV_add : ∀ x y, x ∈ V → y ∈ V → x + y ∈ V :=
    zmod2_three_pair_add_mem (cheinProj hVH qH p) (cheinProj hVH qH q)
  have hW : Loop.IsSubloop W := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change cheinProj hVH qH 1 ∈ V
      rw [cheinProj_one]
      exact Or.inl rfl
    · intro x y hx hy
      change cheinProj hVH qH (x * y) ∈ V
      rw [cheinProj_mul hh₀]
      exact hV_add _ _ hx hy
    · intro x y hx hy
      change cheinProj hVH qH (Quasigroup.ldiv x y) ∈ V
      rw [cheinProj_ldiv hh₀]
      exact hV_add _ _ hx hy
    · intro x y hx hy
      change cheinProj hVH qH (Quasigroup.rdiv x y) ∈ V
      rw [cheinProj_rdiv hh₀]
      exact hV_add _ _ hx hy
  have hcen_mul_l : ∀ z ∈ Loop.center C, ∀ x y : C, (z * x) * y = z * (x * y) :=
    fun z hz x y ↦ (Loop.mem_nucleus_iff.mp hz.1).1 x y
  have hcen_mul_m : ∀ z ∈ Loop.center C, ∀ x y : C, (x * z) * y = x * (z * y) :=
    fun z hz x y ↦ (Loop.mem_nucleus_iff.mp hz.1).2.1 x y
  have hmul_z_pair : ∀ (z₁ z₂ : C), z₁ ∈ Loop.center C → z₂ ∈ Loop.center C →
      ∀ g₁ g₂ : C, (z₁ * g₁) * (z₂ * g₂) = (z₁ * z₂) * (g₁ * g₂) := fun z₁ z₂ hz₁ hz₂ g₁ g₂ ↦ by
    rw [hcen_mul_l z₁ hz₁ g₁ (z₂ * g₂), ← hcen_mul_m z₂ hz₂ g₁ g₂, ← hz₂.2 g₁,
      hcen_mul_l z₂ hz₂ g₁ g₂, ← hcen_mul_l z₁ hz₁ z₂ (g₁ * g₂)]
  have hdecomp_W : ∀ x ∈ W, ∃ z ∈ Loop.center C, ∃ g : C,
      g ∈ Loop.subloopClosure ({p, q} : Set C) ∧ x = z * g := by
    intro x hx
    have hpick : ∃ g ∈ Loop.subloopClosure ({p, q} : Set C),
        cheinProj hVH qH g = cheinProj hVH qH x := by
      have hp_cl : p ∈ Loop.subloopClosure ({p, q} : Set C) :=
        Loop.subset_subloopClosure _ (Or.inl rfl)
      have hq_cl : q ∈ Loop.subloopClosure ({p, q} : Set C) :=
        Loop.subset_subloopClosure _ (Or.inr rfl)
      rcases hx with h | h | h | h
      · exact ⟨1, (Loop.isSubloop_subloopClosure _).one_mem, by rw [cheinProj_one, h]⟩
      · exact ⟨p, hp_cl, h.symm⟩
      · exact ⟨q, hq_cl, h.symm⟩
      · exact ⟨p * q, (Loop.isSubloop_subloopClosure _).mul_mem hp_cl hq_cl,
          by rw [cheinProj_mul hh₀, h]⟩
    obtain ⟨g, hg, hpg⟩ := hpick
    refine ⟨Quasigroup.rdiv x g, (cheinProj_eq_zero_iff hh₀ qH _).mp ?_, g, hg,
      (Quasigroup.rdiv_mul_cancel x g).symm⟩
    rw [cheinProj_rdiv hh₀, hpg]
    exact zmod2_three_add_self _
  refine ⟨hW, fun x y z hx hy hz ↦ ?_⟩
  obtain ⟨z₁, hz₁, g₁, hg₁, rfl⟩ := hdecomp_W x hx
  obtain ⟨z₂, hz₂, g₂, hg₂, rfl⟩ := hdecomp_W y hy
  obtain ⟨z₃, hz₃, g₃, hg₃, rfl⟩ := hdecomp_W z hz
  have hcl := hM.mul_assoc_of_two_gen p q hg₁ hg₂ hg₃
  have hz₁₂ : z₁ * z₂ ∈ Loop.center C := Loop.isNormalSubloop_center.isSubloop.mul_mem hz₁ hz₂
  have hz₂₃ : z₂ * z₃ ∈ Loop.center C := Loop.isNormalSubloop_center.isSubloop.mul_mem hz₂ hz₃
  calc ((z₁ * g₁) * (z₂ * g₂)) * (z₃ * g₃)
      = ((z₁ * z₂) * (g₁ * g₂)) * (z₃ * g₃) := by rw [hmul_z_pair z₁ z₂ hz₁ hz₂ g₁ g₂]
    _ = ((z₁ * z₂) * z₃) * ((g₁ * g₂) * g₃) := hmul_z_pair (z₁ * z₂) z₃ hz₁₂ hz₃ (g₁ * g₂) g₃
    _ = (z₁ * (z₂ * z₃)) * (g₁ * (g₂ * g₃)) := by rw [hcen_mul_l z₁ hz₁ z₂ z₃, hcl]
    _ = (z₁ * g₁) * ((z₂ * g₂) * (z₃ * g₃)) := by
          rw [← hmul_z_pair z₁ (z₂ * z₃) hz₁ hz₂₃ g₁ (g₂ * g₃),
            ← hmul_z_pair z₂ z₃ hz₂ hz₃ g₂ g₃]

/-- Splitting a Chein loop along an `𝔽₂³`-basis `(p, q, r)` into `CheinLoop W hV4W g₀W`. -/
private lemma cheinLoop_basis_split_of {H : Type*} [Group H]
    {hVH : Loop.IsKleinFourCentralQuotient H} {h₀ : H} (hh₀ : h₀ ∈ Subgroup.center H)
    (qH : H ⧸ Subgroup.center H ≃* Multiplicative (ZMod 2 × ZMod 2))
    {p q r : Loop.CheinLoop H hVH h₀}
    (hp0 : cheinProj hVH qH p ≠ 0) (hq0 : cheinProj hVH qH q ≠ 0)
    (hpq : cheinProj hVH qH p ≠ cheinProj hVH qH q)
    (hr0 : cheinProj hVH qH r ≠ 0) (hrp : cheinProj hVH qH r ≠ cheinProj hVH qH p)
    (hrq : cheinProj hVH qH r ≠ cheinProj hVH qH q)
    (hrpq : cheinProj hVH qH r ≠ cheinProj hVH qH p + cheinProj hVH qH q)
    (hW : Loop.IsSubloop {x : Loop.CheinLoop H hVH h₀ | cheinProj hVH qH x ∈
      ({0, cheinProj hVH qH p, cheinProj hVH qH q, cheinProj hVH qH p + cheinProj hVH qH q} :
        Set _)})
    (hW_assoc : ∀ x y z : Loop.CheinLoop H hVH h₀,
      x ∈ {x : Loop.CheinLoop H hVH h₀ | cheinProj hVH qH x ∈
        ({0, cheinProj hVH qH p, cheinProj hVH qH q, cheinProj hVH qH p + cheinProj hVH qH q} :
          Set _)} →
      y ∈ {x : Loop.CheinLoop H hVH h₀ | cheinProj hVH qH x ∈
        ({0, cheinProj hVH qH p, cheinProj hVH qH q, cheinProj hVH qH p + cheinProj hVH qH q} :
          Set _)} →
      z ∈ {x : Loop.CheinLoop H hVH h₀ | cheinProj hVH qH x ∈
        ({0, cheinProj hVH qH p, cheinProj hVH qH q, cheinProj hVH qH p + cheinProj hVH qH q} :
          Set _)} →
      (x * y) * z = x * (y * z)) :
    let C := Loop.CheinLoop H hVH h₀
    let W : Set C := {x : C | cheinProj hVH qH x ∈
      ({0, cheinProj hVH qH p, cheinProj hVH qH q, cheinProj hVH qH p + cheinProj hVH qH q} :
        Set _)}
    let _ : Group W := hW.groupOfMulAssoc hW_assoc
    ∃ (hV4W : Loop.IsKleinFourCentralQuotient W) (g₀W : W),
      g₀W.1 = r * r ∧ g₀W ∈ Subgroup.center W ∧
      Nonempty (Loop.CheinLoop W hV4W g₀W ≃* C) := by
  classical
  intro C W
  have hRA : Loop.IsRALoop C := Loop.CheinLoop.isRALoop hh₀
  have hM : Loop.IsMoufang C := hRA.isMoufang
  let V : Set (ZMod 2 × ZMod 2 × ZMod 2) :=
    {0, cheinProj hVH qH p, cheinProj hVH qH q, cheinProj hVH qH p + cheinProj hVH qH q}
  have hV_add : ∀ x y, x ∈ V → y ∈ V → x + y ∈ V :=
    zmod2_three_pair_add_mem (cheinProj hVH qH p) (cheinProj hVH qH q)
  let _ : Group W := hW.groupOfMulAssoc hW_assoc
  have hmul_coe : ∀ a b : W, ((a * b : W) : C) = a.1 * b.1 := fun _ _ ↦ rfl
  have hpW : p ∈ W := Or.inr (Or.inl rfl)
  have hqW : q ∈ W := Or.inr (Or.inr (Or.inl rfl))
  let toZ2Pair : ZMod 2 × ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 := fun x ↦
    if x = 0 then (0, 0)
    else if x = cheinProj hVH qH p then (1, 0)
    else if x = cheinProj hVH qH q then (0, 1)
    else (1, 1)
  have hpq0 : cheinProj hVH qH p + cheinProj hVH qH q ≠ 0 :=
    fun h ↦ hpq ((zmod2_three_add_eq_zero_iff _ _).mp h)
  have hpq_p : cheinProj hVH qH p + cheinProj hVH qH q ≠ cheinProj hVH qH p :=
    fun h ↦ hq0 ((zmod2_three_add_eq_left_iff _ _).mp h)
  have hpq_q : cheinProj hVH qH p + cheinProj hVH qH q ≠ cheinProj hVH qH q :=
    fun h ↦ hp0 ((zmod2_three_add_eq_right_iff _ _).mp h)
  have htz0 : toZ2Pair 0 = (0, 0) := by simp [toZ2Pair]
  have htzp : toZ2Pair (cheinProj hVH qH p) = (1, 0) := by
    dsimp only [toZ2Pair]
    simp only [hp0, ↓reduceIte]
  have htzq : toZ2Pair (cheinProj hVH qH q) = (0, 1) := by
    dsimp only [toZ2Pair]
    simp only [hq0, hpq.symm, ↓reduceIte]
  have htzpq : toZ2Pair (cheinProj hVH qH p + cheinProj hVH qH q) = (1, 1) := by
    dsimp only [toZ2Pair]
    simp only [hpq0, hpq_p, hpq_q, ↓reduceIte]
  have htoZ2_add : ∀ x y : ZMod 2 × ZMod 2 × ZMod 2, x ∈ V → y ∈ V →
      toZ2Pair (x + y) = toZ2Pair x + toZ2Pair y := by
    intro x y hx hy
    have h2 := zmod2_three_add_self
    have hL := zmod2_three_add_cancel_left
    have hR := zmod2_three_add_cancel_right
    have hc : ∀ z₁ z₂ : ZMod 2 × ZMod 2 × ZMod 2, z₁ + z₂ = z₂ + z₁ := add_comm
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · rw [zero_add, htz0]; decide
    · rw [zero_add, htz0, htzp]; decide
    · rw [zero_add, htz0, htzq]; decide
    · rw [zero_add, htz0, htzpq]; decide
    · rw [add_zero, htz0, htzp]; decide
    · rw [h2, htz0, htzp]; decide
    · rw [htzp, htzq, htzpq]; decide
    · rw [hL, htzp, htzq, htzpq]; decide
    · rw [add_zero, htz0, htzq]; decide
    · rw [hc, htzp, htzq, htzpq]; decide
    · rw [h2, htz0, htzq]; decide
    · rw [htzq, htzpq, hc (cheinProj hVH qH p), hL, htzp]; decide
    · rw [add_zero, htz0, htzpq]; decide
    · rw [htzpq, htzp, hc (cheinProj hVH qH p + cheinProj hVH qH q), hL, htzq]; decide
    · rw [hR, htzp, htzq, htzpq]; decide
    · rw [h2, htz0, htzpq]; decide
  let θ : W →* Multiplicative (ZMod 2 × ZMod 2) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (toZ2Pair (cheinProj hVH qH x.1))
      map_one' := by
        change Multiplicative.ofAdd (toZ2Pair (cheinProj hVH qH 1)) = 1
        rw [cheinProj_one, htz0]
        rfl
      map_mul' := fun x y ↦ by
        change Multiplicative.ofAdd (toZ2Pair (cheinProj hVH qH (x.1 * y.1))) = _
        rw [cheinProj_mul hh₀, htoZ2_add _ _ x.2 y.2]
        rfl }
  have hθ_surj : Function.Surjective θ := by
    intro y
    rcases Multiplicative.ofAdd.surjective y with ⟨⟨c₁, c₂⟩, rfl⟩
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by revert z; decide
    rcases h01 c₁ with rfl | rfl <;> rcases h01 c₂ with rfl | rfl
    · exact ⟨1, map_one θ⟩
    · refine ⟨⟨q, hqW⟩, ?_⟩
      change Multiplicative.ofAdd (toZ2Pair (cheinProj hVH qH q)) = _
      rw [htzq]
    · refine ⟨⟨p, hpW⟩, ?_⟩
      change Multiplicative.ofAdd (toZ2Pair (cheinProj hVH qH p)) = _
      rw [htzp]
    · refine ⟨⟨p, hpW⟩ * ⟨q, hqW⟩, ?_⟩
      rw [map_mul]
      have h1 : θ ⟨p, hpW⟩ = Multiplicative.ofAdd (1, 0) := by
        change Multiplicative.ofAdd (toZ2Pair (cheinProj hVH qH p)) = _
        rw [htzp]
      have h2 : θ ⟨q, hqW⟩ = Multiplicative.ofAdd (0, 1) := by
        change Multiplicative.ofAdd (toZ2Pair (cheinProj hVH qH q)) = _
        rw [htzq]
      rw [h1, h2]
      rfl
  have hcen_W : ∀ z : W, z ∈ Subgroup.center W ↔ z.1 ∈ Loop.center C := fun z ↦ by
    refine ⟨fun hz ↦ (cheinProj_eq_zero_iff hh₀ qH z.1).mp ?_, fun hz ↦
      Subgroup.mem_center_iff.mpr fun w ↦ Subtype.ext (hz.2 w.1).symm⟩
    have hzp : z.1 * p = p * z.1 :=
      (congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨p, hpW⟩)).symm
    have hzq : z.1 * q = q * z.1 :=
      (congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨q, hqW⟩)).symm
    rw [chein_comm_iff_proj hh₀ qH] at hzp hzq
    rcases z.2 with h | h | h | h
    · exact h
    · exfalso
      rcases hzq with h0 | h0 | h0
      · exact hp0 (h.symm.trans h0)
      · exact hq0 h0
      · exact hpq (h.symm.trans h0)
    · exfalso
      rcases hzp with h0 | h0 | h0
      · exact hq0 (h.symm.trans h0)
      · exact hp0 h0
      · exact hpq.symm (h.symm.trans h0)
    · exfalso
      rcases hzp with h0 | h0 | h0
      · exact hpq0 (h.symm.trans h0)
      · exact hp0 h0
      · exact hpq_p (h.symm.trans h0)
  have hθ_ker : θ.ker = Subgroup.center W := by
    ext z
    rw [MonoidHom.mem_ker, hcen_W, ← cheinProj_eq_zero_iff hh₀ qH]
    change Multiplicative.ofAdd (toZ2Pair (cheinProj hVH qH z.1)) = 1 ↔ _
    have h0 : Multiplicative.ofAdd (toZ2Pair (cheinProj hVH qH z.1)) = 1 ↔
        toZ2Pair (cheinProj hVH qH z.1) = (0, 0) :=
      ⟨fun h ↦ congrArg Multiplicative.toAdd h, fun h ↦ congrArg Multiplicative.ofAdd h⟩
    rw [h0]
    rcases z.2 with h | h | h | h
    · rw [h, htz0]; simp
    · rw [h, htzp]; simp [hp0]
    · rw [h, htzq]; simp [hq0]
    · rw [h, htzpq]; simp [hpq0]
  have hV4W : Loop.IsKleinFourCentralQuotient W :=
    (Loop.isKleinFourCentralQuotient_def W).mpr
      ⟨(QuotientGroup.congr (Subgroup.center W) θ.ker (MulEquiv.refl W)
          (by ext z; simp [hθ_ker])).trans
        (QuotientGroup.quotientKerEquivOfSurjective θ hθ_surj)⟩
  let sC : C := ⟨Loop.centralCommutator hVH, false⟩
  have hsC_cen : sC ∈ Loop.center C :=
    (Loop.CheinLoop.mem_center_iff hh₀ sC).mpr ⟨rfl, Loop.centralCommutator_mem_center hVH⟩
  have hsC_W : sC ∈ W := by
    change cheinProj hVH qH sC ∈ V
    rw [(cheinProj_eq_zero_iff hh₀ qH sC).mpr hsC_cen]
    exact Or.inl rfl
  have hsC_sq : sC * sC = 1 := Loop.CheinLoop.ext (Loop.centralCommutator_mul_self hVH) rfl
  have hsC_ne : sC ≠ 1 := fun h ↦
    Loop.centralCommutator_ne_one hVH (congrArg Loop.CheinLoop.fst h)
  have hflip_W : ∀ g : W,
      ((Loop.centralFlip hV4W g : W) : C) =
        if g.1 ∈ Loop.center C then g.1 else g.1 * sC := by
    have hpq_ne : p * q ≠ q * p := fun h ↦ by
      rw [chein_comm_iff_proj hh₀ qH] at h
      rcases h with h | h | h
      · exact hp0 h
      · exact hq0 h
      · exact hpq h
    have hs_W : Loop.centralCommutator hV4W = ⟨sC, hsC_W⟩ := by
      have hcomm_eq : ⁅(⟨p, hpW⟩ : W), (⟨q, hqW⟩ : W)⁆ = ⟨sC, hsC_W⟩ := by
        have hmul := (chein_comm_or_centralCommutator hh₀ p q).resolve_left hpq_ne
        apply Subtype.ext
        have hinv : ⁅(⟨p, hpW⟩ : W), (⟨q, hqW⟩ : W)⁆ * (⟨q, hqW⟩ * ⟨p, hpW⟩) =
            ⟨p, hpW⟩ * ⟨q, hqW⟩ := by
          simp [commutatorElement_def, mul_assoc]
        have h1 := congrArg Subtype.val hinv
        rw [hmul_coe, hmul_coe, hmul_coe, hmul] at h1
        exact Quasigroup.mul_right_cancel h1
      have hne : ⁅(⟨p, hpW⟩ : W), (⟨q, hqW⟩ : W)⁆ ≠ 1 := fun h ↦
        hsC_ne (congrArg Subtype.val (hcomm_eq.symm.trans h))
      exact (Loop.commutatorElement_eq_centralCommutator_of_ne_one hV4W hne).symm.trans hcomm_eq
    intro g
    by_cases hg : g.1 ∈ Loop.center C
    · simp only [Loop.centralFlip_of_mem_center hV4W ((hcen_W g).mpr hg), hg, ↓reduceIte]
    · have hgW : g ∉ Subgroup.center W := fun h ↦ hg ((hcen_W g).mp h)
      simp only [Loop.centralFlip_of_not_mem_center hV4W hgW, hg, ↓reduceIte, hmul_coe, hs_W]
  have hr_not_V : cheinProj hVH qH r ∉ V := by
    rintro (h | h | h | h)
    · exact hr0 h
    · exact hrp h
    · exact hrq h
    · exact hrpq h
  have hcen_mul_l : ∀ z ∈ Loop.center C, ∀ x y : C, (z * x) * y = z * (x * y) :=
    fun z hz x y ↦ (Loop.mem_nucleus_iff.mp hz.1).1 x y
  have hcen_mul_m : ∀ z ∈ Loop.center C, ∀ x y : C, (x * z) * y = x * (z * y) :=
    fun z hz x y ↦ (Loop.mem_nucleus_iff.mp hz.1).2.1 x y
  have h_not_assoc_basis : ∀ g₁ g₂ : W, g₁ * g₂ ≠ g₂ * g₁ →
      ¬ Loop.Associates g₁.1 g₂.1 r := fun g₁ g₂ hg₁₂ hass ↦ by
    let K := Loop.subloopClosure ({g₁.1, g₂.1, r} : Set C)
    let _ : Group K := hM.groupOfSubloopClosure hass
    let x₁ : K := ⟨g₁.1, Loop.subset_subloopClosure _ (Or.inl rfl)⟩
    let x₂ : K := ⟨g₂.1, Loop.subset_subloopClosure _ (Or.inr (Or.inl rfl))⟩
    let x₃ : K := ⟨r, Loop.subset_subloopClosure _ (Or.inr (Or.inr rfl))⟩
    have hK_mul : ∀ a b : K, ((a * b : K) : C) = a.1 * b.1 := fun _ _ ↦ rfl
    have hg₁_ne0 : cheinProj hVH qH g₁.1 ≠ 0 := fun h ↦
      hg₁₂ (Subtype.ext ((chein_comm_iff_proj hh₀ qH g₁.1 g₂.1).mpr (Or.inl h)))
    have hg₂_ne0 : cheinProj hVH qH g₂.1 ≠ 0 := fun h ↦
      hg₁₂ (Subtype.ext ((chein_comm_iff_proj hh₀ qH g₁.1 g₂.1).mpr (Or.inr (Or.inl h))))
    have hg₁₂_ne : cheinProj hVH qH g₁.1 ≠ cheinProj hVH qH g₂.1 := fun h ↦
      hg₁₂ (Subtype.ext ((chein_comm_iff_proj hh₀ qH g₁.1 g₂.1).mpr (Or.inr (Or.inr h))))
    have hr1 : cheinProj hVH qH r ≠ cheinProj hVH qH g₁.1 := fun h ↦ hr_not_V (h ▸ g₁.2)
    have hr2 : cheinProj hVH qH r ≠ cheinProj hVH qH g₂.1 := fun h ↦ hr_not_V (h ▸ g₂.2)
    have hr12 : cheinProj hVH qH r ≠ cheinProj hVH qH g₁.1 + cheinProj hVH qH g₂.1 :=
      fun h ↦ hr_not_V (h ▸ hV_add _ _ g₁.2 g₂.2)
    have hK_comm_or : ∀ a b : K, a * b = b * a ∨
        (a * b : K).1 = sC * (b * a : K).1 := fun a b ↦
      (chein_comm_or_centralCommutator hh₀ a.1 b.1).imp Subtype.ext id
    have hK_comm_cen : ∀ a b : K, ⁅a, b⁆ ∈ Subgroup.center K := fun a b ↦ by
      rcases hK_comm_or a b with h | h
      · rw [commutatorElement_eq_one_iff_mul_comm.mpr h]; exact Subgroup.one_mem _
      · have hsK : ⁅a, b⁆.1 = sC := by
          have hc : ⁅a, b⁆ * (b * a) = a * b := by simp [commutatorElement_def, mul_assoc]
          have hc1 := congrArg Subtype.val hc
          rw [hK_mul, h] at hc1
          exact Quasigroup.mul_right_cancel hc1
        exact Subgroup.mem_center_iff.mpr fun w ↦ Subtype.ext (by
          rw [hK_mul, hK_mul, hsK]
          exact (hsC_cen.2 w.1).symm)
    have hK_mul_l : ∀ a b c : K, ⁅a * b, c⁆ = ⁅a, c⁆ * ⁅b, c⁆ := fun a b c ↦ by
      rw [commutatorElement_mul_left_eq_conj_mul,
        Subgroup.mem_center_iff.mp (hK_comm_cen b c) a, mul_inv_cancel_right,
        Subgroup.mem_center_iff.mp (hK_comm_cen a c) ⁅b, c⁆]
    let ωK : K → K → ZMod 2 := fun a b ↦ if ⁅a, b⁆ = 1 then 0 else 1
    have hωK_zero : ∀ a b : K, ωK a b = 0 ↔ a * b = b * a := fun a b ↦ by
      dsimp only [ωK]
      rw [← commutatorElement_eq_one_iff_mul_comm]
      split_ifs with h <;> simp [h]
    have hz2_one_add : (1 : ZMod 2) + 1 = 0 := by decide
    have hωK_mul_l : ∀ a b c : K, ωK (a * b) c = ωK a c + ωK b c := fun a b c ↦ by
      dsimp only [ωK]
      rw [hK_mul_l a b c]
      have hne1 : ∀ u v : K, ⁅u, v⁆ ≠ 1 → ⁅u, v⁆.1 = sC := fun u v hne ↦ by
        rcases hK_comm_or u v with h | h
        · exact absurd (commutatorElement_eq_one_iff_mul_comm.mpr h) hne
        · have hc : ⁅u, v⁆ * (v * u) = u * v := by simp [commutatorElement_def, mul_assoc]
          have hc1 := congrArg Subtype.val hc
          rw [hK_mul, h] at hc1
          exact Quasigroup.mul_right_cancel hc1
      by_cases ha : ⁅a, c⁆ = 1 <;> by_cases hb : ⁅b, c⁆ = 1
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
      · have hsq : ⁅a, c⁆ * ⁅b, c⁆ = 1 := Subtype.ext (by
          rw [hK_mul, hne1 a c ha, hne1 b c hb, hsC_sq]; rfl)
        simp [ha, hb, hsq, hz2_one_add]
    have hωK_symm : ∀ a b : K, ωK a b = ωK b a := fun a b ↦ by
      dsimp only [ωK]
      have hiff : ⁅a, b⁆ = 1 ↔ ⁅b, a⁆ = 1 := by
        simp [commutatorElement_eq_one_iff_mul_comm, eq_comm]
      by_cases h : ⁅a, b⁆ = 1
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h]
    have hωK_self : ∀ a : K, ωK a a = 0 := fun a ↦ by simp [ωK]
    let c23 := ωK x₂ x₃
    let c13 := ωK x₁ x₃
    let c12 := ωK x₁ x₂
    let vK : K := if c23 = 0 ∧ c13 = 0 ∧ c12 = 0 then x₁
      else (if c23 = 1 then x₁ else 1) * (if c13 = 1 then x₂ else 1) *
        (if c12 = 1 then x₃ else 1)
    have hvK_comm : vK * x₁ = x₁ * vK ∧ vK * x₂ = x₂ * vK ∧ vK * x₃ = x₃ * vK := by
      rw [← hωK_zero, ← hωK_zero, ← hωK_zero]
      by_cases h0 : c23 = 0 ∧ c13 = 0 ∧ c12 = 0
      · simp only [vK, h0, and_self, ↓reduceIte]
        exact ⟨hωK_self x₁, h0.2.2, h0.2.1⟩
      · simp only [vK, h0, ↓reduceIte, hωK_mul_l]
        have hf : ∀ (z : ZMod 2) (x y : K),
            ωK (if z = 1 then x else 1) y = z * ωK x y := fun z x y ↦ by
          have h01 : z = 0 ∨ z = 1 := by revert z; decide
          rcases h01 with rfl | rfl
          · have h0ne1 : (0 : ZMod 2) ≠ 1 := by decide
            simp [ωK, h0ne1]
          · simp [ωK]
        rw [hf c23 x₁ x₁, hf c13 x₂ x₁, hf c12 x₃ x₁,
          hf c23 x₁ x₂, hf c13 x₂ x₂, hf c12 x₃ x₂,
          hf c23 x₁ x₃, hf c13 x₂ x₃, hf c12 x₃ x₃,
          hωK_self x₁, hωK_self x₂, hωK_self x₃,
          hωK_symm x₂ x₁, hωK_symm x₃ x₁, hωK_symm x₃ x₂]
        have hsymm : ∀ a b c : ZMod 2,
            (a * 0 + b * c + c * b = 0) ∧ (a * c + b * 0 + c * a = 0) ∧
              (a * b + b * a + c * 0 = 0) := by decide
        exact hsymm c23 c13 c12
    have hvK_proj_ne : cheinProj hVH qH vK.1 ≠ 0 := by
      by_cases h0 : c23 = 0 ∧ c13 = 0 ∧ c12 = 0
      · simp only [vK, h0, and_self, ↓reduceIte]
        exact hg₁_ne0
      · have hsmul : ∀ (a : ZMod 2) (x : K),
            cheinProj hVH qH (if a = 1 then x else (1 : K)).1 = a • cheinProj hVH qH x.1 := by
          intro a x
          have h01 : a = 0 ∨ a = 1 := by revert a; decide
          rcases h01 with rfl | rfl
          · have h0ne1 : (0 : ZMod 2) ≠ 1 := by decide
            simp only [h0ne1, ↓reduceIte, zero_smul]
            exact cheinProj_one qH
          · simp only [↓reduceIte, one_smul]
        dsimp only [vK]
        simp only [h0, ↓reduceIte]
        rw [hK_mul, hK_mul, cheinProj_mul hh₀, cheinProj_mul hh₀, hsmul, hsmul, hsmul]
        intro hzero
        exact h0 (zmod2_three_lin_indep (cheinProj hVH qH g₁.1) (cheinProj hVH qH g₂.1)
          (cheinProj hVH qH r) hg₁_ne0 hg₂_ne0 hg₁₂_ne hr0 hr1 hr2 hr12 c23 c13 c12 hzero)
    have hc1 := (chein_comm_iff_proj hh₀ qH vK.1 g₁.1).mp (congrArg Subtype.val hvK_comm.1)
    have hc2 := (chein_comm_iff_proj hh₀ qH vK.1 g₂.1).mp (congrArg Subtype.val hvK_comm.2.1)
    rcases hc1 with hc1 | hc1 | hc1
    · exact hvK_proj_ne hc1
    · exact hg₁_ne0 hc1
    · rcases hc2 with hc2 | hc2 | hc2
      · exact hvK_proj_ne hc2
      · exact hg₂_ne0 hc2
      · exact hg₁₂_ne (hc1.symm.trans hc2)
  let g₀W : W := ⟨r * r, by
    change cheinProj hVH qH (r * r) ∈ V
    rw [(cheinProj_eq_zero_iff hh₀ qH _).mpr (Loop.CheinLoop.sq_mem_center hh₀ r)]
    exact Or.inl rfl⟩
  have hg₀W_cen : g₀W ∈ Subgroup.center W :=
    (hcen_W g₀W).mpr (Loop.CheinLoop.sq_mem_center hh₀ r)
  have hu_comm_g : ∀ g : W, r * g.1 = (Loop.centralFlip hV4W g).1 * r := fun g ↦ by
    rw [hflip_W g]
    split_ifs with hg
    · exact (hg.2 r).symm
    · have hrg : r * g.1 ≠ g.1 * r := fun h ↦ by
        rw [chein_comm_iff_proj hh₀ qH] at h
        rcases h with h0 | h0 | h0
        · exact hr0 h0
        · exact hg ((cheinProj_eq_zero_iff hh₀ qH g.1).mp h0)
        · exact hr_not_V (h0 ▸ g.2)
      have hrg' : r * g.1 = sC * (g.1 * r) :=
        (chein_comm_or_centralCommutator hh₀ r g.1).resolve_left hrg
      have hgs : (g.1 * sC) * r = sC * (g.1 * r) := by
        rw [← hsC_cen.2 g.1, hcen_mul_l sC hsC_cen g.1 r]
      exact hrg'.trans hgs.symm
  have hgu_comm : ∀ g : W, g.1 * r = r * (Loop.centralFlip hV4W g).1 := fun g ↦ by
    have h := hu_comm_g (Loop.centralFlip hV4W g)
    rw [Loop.centralFlip_centralFlip] at h
    exact h.symm
  have hsC_mid : ∀ a b : C, a * (b * sC) = sC * (a * b) := fun a b ↦ by
    rw [← hsC_cen.2 b, ← hcen_mul_m sC hsC_cen a b, ← hsC_cen.2 a, hcen_mul_l sC hsC_cen a b]
  have hsC_pull : ∀ a b : C, sC * (a * b) = a * (sC * b) := fun a b ↦ by
    rw [← hcen_mul_l sC hsC_cen a b, hsC_cen.2 a, hcen_mul_m sC hsC_cen a b]
  let φfun : Loop.CheinLoop W hV4W g₀W → C := fun w ↦ if w.snd then w.fst.1 * r else w.fst.1
  have hφ_mul : ∀ w₁ w₂ : Loop.CheinLoop W hV4W g₀W,
      φfun (w₁ * w₂) = φfun w₁ * φfun w₂ := by
    rintro ⟨g₁, (_ | _)⟩ ⟨g₂, (_ | _)⟩ <;>
      simp only [φfun, Loop.CheinLoop.mul_false_false, Loop.CheinLoop.mul_false_true,
        Loop.CheinLoop.mul_true_false, Loop.CheinLoop.mul_true_true, Bool.false_eq_true, ↓reduceIte]
    · exact hmul_coe g₁ g₂
    · rw [hmul_coe]
      by_cases hc : g₁ * g₂ = g₂ * g₁
      · have hc' : g₁.1 * g₂.1 = g₂.1 * g₁.1 := congrArg Subtype.val hc
        rw [← hc']
        have hass : Loop.Associates g₁.1 g₂.1 r := by
          rw [Loop.associates_iff]
          by_contra hnot
          have h1 : ¬ Loop.Associates r g₁.1 g₂.1 := fun h ↦ hnot (hRA.associates_perm h).2.2.1
          have hb := (hRA.mul_eq_of_not_associates h1).1
          rw [← hmul_coe g₂ g₁, ← hc, hmul_coe] at hb
          exact h1 ((Loop.associates_iff _ _ _).mpr hb)
        exact (Loop.associates_iff _ _ _).mp hass
      · have hnot : ¬ Loop.Associates g₂.1 g₁.1 r :=
          h_not_assoc_basis g₂ g₁ (Ne.symm hc)
        exact (hRA.mul_eq_of_not_associates hnot).2
    · rw [hmul_coe, hflip_W g₂]
      by_cases hc : g₁ * g₂ = g₂ * g₁
      · have hass12r : Loop.Associates g₁.1 g₂.1 r := by
          rw [Loop.associates_iff]
          by_contra hnot
          have h1 : ¬ Loop.Associates r g₁.1 g₂.1 := fun h ↦ hnot (hRA.associates_perm h).2.2.1
          have hb := (hRA.mul_eq_of_not_associates h1).1
          rw [← hmul_coe g₂ g₁, ← hc, hmul_coe] at hb
          exact h1 ((Loop.associates_iff _ _ _).mpr hb)
        have hass1r2 := (hRA.associates_perm hass12r).1
        split_ifs with hg₂
        · rw [(Loop.associates_iff _ _ _).mp hass12r, hg₂.2 r,
            (Loop.associates_iff _ _ _).mp hass1r2]
        · have hrg₂ : r * g₂.1 ≠ g₂.1 * r := fun h ↦ by
            rw [chein_comm_iff_proj hh₀ qH] at h
            rcases h with h0 | h0 | h0
            · exact hr0 h0
            · exact hg₂ ((cheinProj_eq_zero_iff hh₀ qH g₂.1).mp h0)
            · exact hr_not_V (h0 ▸ g₂.2)
          have hrg₂' : r * g₂.1 = sC * (g₂.1 * r) :=
            (chein_comm_or_centralCommutator hh₀ r g₂.1).resolve_left hrg₂
          calc (g₁.1 * (g₂.1 * sC)) * r
              = (sC * (g₁.1 * g₂.1)) * r := by rw [hsC_mid g₁.1 g₂.1]
            _ = sC * ((g₁.1 * g₂.1) * r) := hcen_mul_l sC hsC_cen _ _
            _ = sC * (g₁.1 * (g₂.1 * r)) := by rw [(Loop.associates_iff _ _ _).mp hass12r]
            _ = g₁.1 * (sC * (g₂.1 * r)) := hsC_pull g₁.1 (g₂.1 * r)
            _ = g₁.1 * (r * g₂.1) := by rw [hrg₂']
            _ = (g₁.1 * r) * g₂.1 := ((Loop.associates_iff _ _ _).mp hass1r2).symm
      · have hg₂_nc : g₂.1 ∉ Loop.center C := fun h ↦
          hc (Subtype.ext (h.2 g₁.1).symm)
        simp only [hg₂_nc, ↓reduceIte]
        have hnot12 : ¬ Loop.Associates g₁.1 g₂.1 r := h_not_assoc_basis g₁ g₂ hc
        have hnot1r2 : ¬ Loop.Associates g₁.1 r g₂.1 := fun h ↦
          hnot12 (hRA.associates_perm h).1
        have hrg₂ : r * g₂.1 ≠ g₂.1 * r := fun h ↦ by
          rw [chein_comm_iff_proj hh₀ qH] at h
          rcases h with h0 | h0 | h0
          · exact hr0 h0
          · exact hg₂_nc ((cheinProj_eq_zero_iff hh₀ qH g₂.1).mp h0)
          · exact hr_not_V (h0 ▸ g₂.2)
        have hrg₂' : g₂.1 * r = sC * (r * g₂.1) :=
          (chein_comm_or_centralCommutator hh₀ g₂.1 r).resolve_left hrg₂.symm
        calc (g₁.1 * (g₂.1 * sC)) * r
            = (sC * (g₁.1 * g₂.1)) * r := by rw [hsC_mid g₁.1 g₂.1]
          _ = sC * ((g₁.1 * g₂.1) * r) := hcen_mul_l sC hsC_cen _ _
          _ = sC * (g₁.1 * (r * g₂.1)) := by
              rw [(hRA.mul_eq_of_not_associates hnot12).1]
          _ = g₁.1 * (sC * (r * g₂.1)) := hsC_pull g₁.1 (r * g₂.1)
          _ = g₁.1 * (g₂.1 * r) := by rw [hrg₂']
          _ = (g₁.1 * r) * g₂.1 := (hRA.mul_eq_of_not_associates hnot1r2).1.symm
    · rw [hmul_coe, hmul_coe]
      have hg₀_eq : g₀W.1 = r * r := rfl
      have hrr_cen : r * r ∈ Loop.center C := Loop.CheinLoop.sq_mem_center hh₀ r
      calc ((g₀W.1 * (Loop.centralFlip hV4W g₂).1) * g₁.1)
          = (r * r) * ((Loop.centralFlip hV4W g₂).1 * g₁.1) := by
              rw [hg₀_eq, hcen_mul_l (r * r) hrr_cen]
        _ = (r * r) * (Loop.centralFlip hV4W (Loop.centralFlip hV4W g₁ * g₂)).1 := by
              rw [Loop.centralFlip_mul, Loop.centralFlip_centralFlip, hmul_coe]
        _ = r * (r * (Loop.centralFlip hV4W (Loop.centralFlip hV4W g₁ * g₂)).1) :=
              hM.isLeftAlternative.left_alt r _
        _ = r * (((Loop.centralFlip hV4W g₁).1 * g₂.1) * r) := by
              rw [← hgu_comm (Loop.centralFlip hV4W g₁ * g₂), hmul_coe]
        _ = (r * (Loop.centralFlip hV4W g₁).1) * (g₂.1 * r) :=
              (hM.moufang_middle_right r _ _).symm
        _ = (g₁.1 * r) * (g₂.1 * r) := by rw [← hgu_comm g₁]
  let φ : Loop.CheinLoop W hV4W g₀W →* C :=
    { toFun := φfun
      map_one' := rfl
      map_mul' := hφ_mul }
  have hV_not_r : ∀ v ∈ V, v + cheinProj hVH qH r ∉ V := fun v hv hvr ↦
    hr_not_V (zmod2_three_add_cancel_left v (cheinProj hVH qH r) ▸ hV_add v _ hv hvr)
  have hφ_bij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨g₁, (_ | _)⟩ ⟨g₂, (_ | _)⟩ h
      · exact congrArg (fun x : W ↦ (⟨x, false⟩ : Loop.CheinLoop W hV4W g₀W)) (Subtype.ext h)
      · exfalso
        change g₁.1 = g₂.1 * r at h
        have hpr : cheinProj hVH qH (g₂.1 * r) ∈ V := by rw [← h]; exact g₁.2
        rw [cheinProj_mul hh₀] at hpr
        exact hV_not_r _ g₂.2 hpr
      · exfalso
        change g₁.1 * r = g₂.1 at h
        have hpr : cheinProj hVH qH (g₁.1 * r) ∈ V := by rw [h]; exact g₂.2
        rw [cheinProj_mul hh₀] at hpr
        exact hV_not_r _ g₁.2 hpr
      · exact congrArg (fun x : W ↦ (⟨x, true⟩ : Loop.CheinLoop W hV4W g₀W))
          (Subtype.ext (Quasigroup.mul_right_cancel h))
    · intro y
      by_cases hy : y ∈ W
      · exact ⟨⟨⟨y, hy⟩, false⟩, rfl⟩
      · have hcov := (zmod2_three_cover (cheinProj hVH qH p) (cheinProj hVH qH q)
          (cheinProj hVH qH r) hp0 hq0 hpq hr0 hrp hrq hrpq).1 (cheinProj hVH qH y)
        have hy_r : Quasigroup.rdiv y r ∈ W := by
          change cheinProj hVH qH (Quasigroup.rdiv y r) ∈ V
          rw [cheinProj_rdiv hh₀]
          exact hcov.resolve_left hy
        exact ⟨⟨⟨Quasigroup.rdiv y r, hy_r⟩, true⟩, Quasigroup.rdiv_mul_cancel y r⟩
  exact ⟨hV4W, g₀W, rfl, hg₀W_cen, ⟨MulEquiv.ofBijective φ hφ_bij⟩⟩

/-- Splitting a Chein loop along an `𝔽₂³`-basis `(p, q, r)` into `CheinLoop W hV4W g₀W`. -/
lemma cheinLoop_basis_split {H : Type*} [Group H]
    {hVH : Loop.IsKleinFourCentralQuotient H} {h₀ : H} (hh₀ : h₀ ∈ Subgroup.center H)
    (qH : H ⧸ Subgroup.center H ≃* Multiplicative (ZMod 2 × ZMod 2))
    {p q r : Loop.CheinLoop H hVH h₀}
    (hp0 : cheinProj hVH qH p ≠ 0) (hq0 : cheinProj hVH qH q ≠ 0)
    (hpq : cheinProj hVH qH p ≠ cheinProj hVH qH q)
    (hr0 : cheinProj hVH qH r ≠ 0) (hrp : cheinProj hVH qH r ≠ cheinProj hVH qH p)
    (hrq : cheinProj hVH qH r ≠ cheinProj hVH qH q)
    (hrpq : cheinProj hVH qH r ≠ cheinProj hVH qH p + cheinProj hVH qH q) :
    let C := Loop.CheinLoop H hVH h₀
    let W : Set C := {x : C | cheinProj hVH qH x ∈
      ({0, cheinProj hVH qH p, cheinProj hVH qH q, cheinProj hVH qH p + cheinProj hVH qH q} :
        Set _)}
    ∃ (hW : Loop.IsSubloop W) (hW_assoc : ∀ x y z : C, x ∈ W → y ∈ W → z ∈ W →
        (x * y) * z = x * (y * z)),
      let _ : Group W := hW.groupOfMulAssoc hW_assoc
      ∃ (hV4W : Loop.IsKleinFourCentralQuotient W) (g₀W : W),
        g₀W.1 = r * r ∧ g₀W ∈ Subgroup.center W ∧
        Nonempty (Loop.CheinLoop W hV4W g₀W ≃* C) := by
  intro C W
  obtain ⟨hW, hW_assoc⟩ := cheinProj_pair_isSubloop_and_assoc hh₀ qH p q
  exact ⟨hW, hW_assoc,
    cheinLoop_basis_split_of hh₀ qH hp0 hq0 hpq hr0 hrp hrq hrpq hW hW_assoc⟩

/-- Any half-isomorphism between two RA-loops implies the existence of a multiplicative
isomorphism between them. -/
lemma halfMulEquiv_raLoop_exists_mulEquiv
    {L L' : Type*} [Loop L] [Loop L'] (hRA : Loop.IsRALoop L) (hRA' : Loop.IsRALoop L')
    (e : HalfMulEquiv L L') : Nonempty (L ≃* L') := by
  by_cases ha : ∀ x y z : L, (x * y) * z = x * (y * z)
  · by_cases ha' : ∀ x y z : L', (x * y) * z = x * (y * z)
    · let _ : Group L := Loop.groupOfMulAssoc ha
      let _ : Group L' := Loop.groupOfMulAssoc ha'
      exact ⟨e.toGroupMulEquiv⟩
    · exfalso
      obtain ⟨H, _, hVH, h₀, hh₀, ⟨e₂⟩⟩ := hRA'.exists_cheinLoop_mulEquiv ha'
      exact halfMulEquiv_group_not_cheinLoop ha hh₀ (e.trans (HalfMulEquiv.ofMulEquiv e₂))
  · by_cases ha' : ∀ x y z : L', (x * y) * z = x * (y * z)
    · exfalso
      obtain ⟨H, _, hVH, h₀, hh₀, ⟨e₁⟩⟩ := hRA.exists_cheinLoop_mulEquiv ha
      have e_symm := e.symmOfIsMoufang hRA.isMoufang hRA'.isMoufang
      exact halfMulEquiv_group_not_cheinLoop ha' hh₀
        (e_symm.trans (HalfMulEquiv.ofMulEquiv e₁))
    · obtain ⟨H₁, _, hV1, h₁, hh₁, ⟨e₁⟩⟩ := hRA.exists_cheinLoop_mulEquiv ha
      obtain ⟨H₂, _, hV2, h₂, hh₂, ⟨e₂⟩⟩ := hRA'.exists_cheinLoop_mulEquiv ha'
      let C₁ := Loop.CheinLoop H₁ hV1 h₁
      let C₂ := Loop.CheinLoop H₂ hV2 h₂
      let qH₁ := Classical.choice ((Loop.isKleinFourCentralQuotient_def H₁).mp hV1)
      let qH₂ := Classical.choice ((Loop.isKleinFourCentralQuotient_def H₂).mp hV2)
      let f : HalfMulEquiv C₁ C₂ :=
        (HalfMulEquiv.ofMulEquiv e₁.symm).trans (e.trans (HalfMulEquiv.ofMulEquiv e₂))
      have hM₁ : Loop.IsMoufang C₁ := (Loop.CheinLoop.isRALoop hh₁).isMoufang
      have hM₂ : Loop.IsMoufang C₂ := (Loop.CheinLoop.isRALoop hh₂).isMoufang
      obtain ⟨x₁, x₂, hx₁₂⟩ := Loop.exists_commutatorElement_eq_centralCommutator hV1
      let p : C₁ := ⟨x₁, false⟩
      let q : C₁ := ⟨x₂, false⟩
      let r : C₁ := ⟨1, true⟩
      have hpq_nc : p * q ≠ q * p := fun h ↦ by
        have hfst := congrArg Loop.CheinLoop.fst h
        simp only [p, q] at hfst
        exact Loop.centralCommutator_ne_one hV1
          (hx₁₂.symm.trans (commutatorElement_eq_one_iff_mul_comm.mpr hfst))
      have hp_proj0 : cheinProj hV1 qH₁ p ≠ 0 := fun h ↦
        hpq_nc ((chein_comm_iff_proj hh₁ qH₁ p q).mpr (Or.inl h))
      have hq_proj0 : cheinProj hV1 qH₁ q ≠ 0 := fun h ↦
        hpq_nc ((chein_comm_iff_proj hh₁ qH₁ p q).mpr (Or.inr (Or.inl h)))
      have hpq_proj : cheinProj hV1 qH₁ p ≠ cheinProj hV1 qH₁ q := fun h ↦
        hpq_nc ((chein_comm_iff_proj hh₁ qH₁ p q).mpr (Or.inr (Or.inr h)))
      have hr_proj0 : cheinProj hV1 qH₁ r ≠ 0 := fun h ↦ by
        have hs := congrArg (fun z : ZMod 2 × ZMod 2 × ZMod 2 ↦ z.2.2) h
        rw [cheinProj_snd_apply] at hs
        exact (by decide : (1 : ZMod 2) ≠ 0) hs
      have hrp_proj : cheinProj hV1 qH₁ r ≠ cheinProj hV1 qH₁ p := fun h ↦ by
        have hs := congrArg (fun z : ZMod 2 × ZMod 2 × ZMod 2 ↦ z.2.2) h
        rw [cheinProj_snd_apply, cheinProj_snd_apply] at hs
        exact (by decide : (1 : ZMod 2) ≠ 0) hs
      have hrq_proj : cheinProj hV1 qH₁ r ≠ cheinProj hV1 qH₁ q := fun h ↦ by
        have hs := congrArg (fun z : ZMod 2 × ZMod 2 × ZMod 2 ↦ z.2.2) h
        rw [cheinProj_snd_apply, cheinProj_snd_apply] at hs
        exact (by decide : (1 : ZMod 2) ≠ 0) hs
      have hrpq_proj : cheinProj hV1 qH₁ r ≠ cheinProj hV1 qH₁ p + cheinProj hV1 qH₁ q :=
        fun h ↦ by
          have hs := congrArg (fun z : ZMod 2 × ZMod 2 × ZMod 2 ↦ z.2.2) h
          change (cheinProj hV1 qH₁ r).2.2 =
            (cheinProj hV1 qH₁ p).2.2 + (cheinProj hV1 qH₁ q).2.2 at hs
          rw [cheinProj_snd_apply, cheinProj_snd_apply, cheinProj_snd_apply] at hs
          exact (by decide : (1 : ZMod 2) ≠ 0 + 0) hs
      let p' : C₂ := f p
      let q' : C₂ := f q
      let r' : C₂ := f r
      have hp'q'_nc : p' * q' ≠ q' * p' := fun h ↦
        hpq_nc ((f.comm_iff_of_isMoufang hM₁ hM₂ p q).mp h)
      have hp'_proj0 : cheinProj hV2 qH₂ p' ≠ 0 := fun h ↦
        hp'q'_nc ((chein_comm_iff_proj hh₂ qH₂ p' q').mpr (Or.inl h))
      have hq'_proj0 : cheinProj hV2 qH₂ q' ≠ 0 := fun h ↦
        hp'q'_nc ((chein_comm_iff_proj hh₂ qH₂ p' q').mpr (Or.inr (Or.inl h)))
      have hp'q'_proj : cheinProj hV2 qH₂ p' ≠ cheinProj hV2 qH₂ q' := fun h ↦
        hp'q'_nc ((chein_comm_iff_proj hh₂ qH₂ p' q').mpr (Or.inr (Or.inr h)))
      have hrp_nc : r * p ≠ p * r := fun h ↦ by
        rw [chein_comm_iff_proj hh₁ qH₁] at h
        rcases h with h | h | h
        · exact hr_proj0 h
        · exact hp_proj0 h
        · exact hrp_proj h
      have hrq_nc : r * q ≠ q * r := fun h ↦ by
        rw [chein_comm_iff_proj hh₁ qH₁] at h
        rcases h with h | h | h
        · exact hr_proj0 h
        · exact hq_proj0 h
        · exact hrq_proj h
      have hrpq_nc : r * (p * q) ≠ (p * q) * r := fun h ↦ by
        rw [chein_comm_iff_proj hh₁ qH₁, cheinProj_mul hh₁] at h
        rcases h with h | h | h
        · exact hr_proj0 h
        · exact hpq_proj ((zmod2_three_add_eq_zero_iff _ _).mp h)
        · exact hrpq_proj h
      have hr'p'_nc : r' * p' ≠ p' * r' := fun h ↦
        hrp_nc ((f.comm_iff_of_isMoufang hM₁ hM₂ r p).mp h)
      have hr'q'_nc : r' * q' ≠ q' * r' := fun h ↦
        hrq_nc ((f.comm_iff_of_isMoufang hM₁ hM₂ r q).mp h)
      have hfpq_proj : cheinProj hV2 qH₂ (f (p * q)) =
          cheinProj hV2 qH₂ p' + cheinProj hV2 qH₂ q' := by
        rcases f.isHalfHom p q with h | h
        · rw [h, cheinProj_mul hh₂]
        · rw [h, cheinProj_mul hh₂, add_comm]
      have hr'pq'_nc : r' * f (p * q) ≠ f (p * q) * r' := fun h ↦
        hrpq_nc ((f.comm_iff_of_isMoufang hM₁ hM₂ r (p * q)).mp h)
      have hr'_proj0 : cheinProj hV2 qH₂ r' ≠ 0 := fun h ↦
        hr'p'_nc ((chein_comm_iff_proj hh₂ qH₂ r' p').mpr (Or.inl h))
      have hr'p'_proj : cheinProj hV2 qH₂ r' ≠ cheinProj hV2 qH₂ p' := fun h ↦
        hr'p'_nc ((chein_comm_iff_proj hh₂ qH₂ r' p').mpr (Or.inr (Or.inr h)))
      have hr'q'_proj : cheinProj hV2 qH₂ r' ≠ cheinProj hV2 qH₂ q' := fun h ↦
        hr'q'_nc ((chein_comm_iff_proj hh₂ qH₂ r' q').mpr (Or.inr (Or.inr h)))
      have hr'pq'_proj : cheinProj hV2 qH₂ r' ≠ cheinProj hV2 qH₂ p' + cheinProj hV2 qH₂ q' :=
        fun h ↦ hr'pq'_nc ((chein_comm_iff_proj hh₂ qH₂ r' (f (p * q))).mpr
          (Or.inr (Or.inr (h.trans hfpq_proj.symm))))
      obtain ⟨hW₁, hW₁_assoc, hV4₁, g₀₁, hg₀₁_eq, _, ⟨eW₁⟩⟩ :=
        cheinLoop_basis_split hh₁ qH₁ hp_proj0 hq_proj0 hpq_proj
          hr_proj0 hrp_proj hrq_proj hrpq_proj
      let W₁ := {x : C₁ | cheinProj hV1 qH₁ x ∈
        ({0, cheinProj hV1 qH₁ p, cheinProj hV1 qH₁ q,
          cheinProj hV1 qH₁ p + cheinProj hV1 qH₁ q} : Set _)}
      let W₂ := {y : C₂ | cheinProj hV2 qH₂ y ∈
        ({0, cheinProj hV2 qH₂ p', cheinProj hV2 qH₂ q',
          cheinProj hV2 qH₂ p' + cheinProj hV2 qH₂ q'} : Set _)}
      have hW₁_comm_iff : ∀ x : C₁, x ∈ W₁ ↔
          x * p = p * x ∨ x * q = q * x ∨ x * (p * q) = (p * q) * x := fun x ↦ by
        simp only [W₁, Set.mem_insert_iff, Set.mem_singleton_iff,
          chein_comm_iff_proj hh₁ qH₁, cheinProj_mul hh₁]
        have hpq0 : cheinProj hV1 qH₁ p + cheinProj hV1 qH₁ q ≠ 0 :=
          fun h ↦ hpq_proj ((zmod2_three_add_eq_zero_iff _ _).mp h)
        constructor
        · rintro (h | h | h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr (Or.inr h))
          · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · rintro ((h | h | h) | (h | h | h) | (h | h | h))
          · exact Or.inl h
          · exact absurd h hp_proj0
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact absurd h hq_proj0
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inl h
          · exact absurd h hpq0
          · exact Or.inr (Or.inr (Or.inr h))
      have hW₂_comm_iff : ∀ y : C₂, y ∈ W₂ ↔
          y * p' = p' * y ∨ y * q' = q' * y ∨ y * f (p * q) = f (p * q) * y := fun y ↦ by
        simp only [W₂, Set.mem_insert_iff, Set.mem_singleton_iff,
          chein_comm_iff_proj hh₂ qH₂, hfpq_proj]
        have hpq0 : cheinProj hV2 qH₂ p' + cheinProj hV2 qH₂ q' ≠ 0 :=
          fun h ↦ hp'q'_proj ((zmod2_three_add_eq_zero_iff _ _).mp h)
        constructor
        · rintro (h | h | h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr (Or.inr h))
          · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · rintro ((h | h | h) | (h | h | h) | (h | h | h))
          · exact Or.inl h
          · exact absurd h hp'_proj0
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact absurd h hq'_proj0
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inl h
          · exact absurd h hpq0
          · exact Or.inr (Or.inr (Or.inr h))
      have hf_mem_iff : ∀ x : C₁, f x ∈ W₂ ↔ x ∈ W₁ := fun x ↦ by
        rw [hW₂_comm_iff, hW₁_comm_iff]
        rw [f.comm_iff_of_isMoufang hM₁ hM₂ x p,
          f.comm_iff_of_isMoufang hM₁ hM₂ x q,
          f.comm_iff_of_isMoufang hM₁ hM₂ x (p * q)]
      let _ : Group W₁ := hW₁.groupOfMulAssoc hW₁_assoc
      obtain ⟨hW₂, hW₂_assoc⟩ := cheinProj_pair_isSubloop_and_assoc hh₂ qH₂ p' q'
      let _ : Group W₂ := hW₂.groupOfMulAssoc hW₂_assoc
      let fW : HalfMulEquiv W₁ W₂ :=
        { toFun := fun x ↦ ⟨f x.1, (hf_mem_iff x.1).mpr x.2⟩
          invFun := fun y ↦ ⟨f.toEquiv.symm y.1, by
            have hy := y.2
            rw [← f.apply_toEquiv_symm_apply y.1, hf_mem_iff] at hy
            exact hy⟩
          left_inv := fun x ↦ Subtype.ext (f.left_inv x.1)
          right_inv := fun y ↦ Subtype.ext (f.right_inv y.1)
          map_mul_or := fun x y ↦ by
            rcases f.isHalfHom x.1 y.1 with h | h
            · left; exact Subtype.ext h
            · right; exact Subtype.ext h }
      let ψ : W₁ ≃* W₂ :=
        match fW.toMulEquivSum with
        | Sum.inl φ => φ
        | Sum.inr χ =>
          χ.trans
            { toFun := fun y ↦ y.unop⁻¹
              invFun := fun z ↦ MulOpposite.op z⁻¹
              left_inv := fun y ↦ by simp only [inv_inv, MulOpposite.op_unop]
              right_inv := fun z ↦ by simp only [MulOpposite.unop_op, inv_inv]
              map_mul' := fun y₁ y₂ ↦ by simp only [MulOpposite.unop_mul, mul_inv_rev] }
      let r'' : C₂ :=
        match fW.toMulEquivSum with
        | Sum.inl _ => r'
        | Sum.inr _ => Loop.leftInv r'
      have hr''_proj : cheinProj hV2 qH₂ r'' = cheinProj hV2 qH₂ r' := by
        dsimp only [r'']
        cases hsum : fW.toMulEquivSum with
        | inl _ => rfl
        | inr _ =>
            dsimp only
            have h1 := congrArg (cheinProj hV2 qH₂) (Loop.leftInv_mul r')
            rw [cheinProj_mul hh₂, cheinProj_one] at h1
            exact (zmod2_three_add_eq_zero_iff _ _).mp h1
      have hr''0 : cheinProj hV2 qH₂ r'' ≠ 0 := hr''_proj.symm ▸ hr'_proj0
      have hr''p' : cheinProj hV2 qH₂ r'' ≠ cheinProj hV2 qH₂ p' := hr''_proj.symm ▸ hr'p'_proj
      have hr''q' : cheinProj hV2 qH₂ r'' ≠ cheinProj hV2 qH₂ q' := hr''_proj.symm ▸ hr'q'_proj
      have hr''pq' : cheinProj hV2 qH₂ r'' ≠ cheinProj hV2 qH₂ p' + cheinProj hV2 qH₂ q' :=
        hr''_proj.symm ▸ hr'pq'_proj
      obtain ⟨hV4₂, g₀₂, hg₀₂_eq, _, ⟨eW₂⟩⟩ :=
        cheinLoop_basis_split_of hh₂ qH₂ hp'_proj0 hq'_proj0 hp'q'_proj
          hr''0 hr''p' hr''q' hr''pq' hW₂ hW₂_assoc
      have hψ_g₀ : ψ g₀₁ = g₀₂ := by
        apply Subtype.ext
        rw [hg₀₂_eq]
        dsimp only [ψ, r'']
        cases hsum : fW.toMulEquivSum with
        | inl φ =>
            have h1 := fW.coe_inl_of_toMulEquivSum hsum g₀₁
            change (φ g₀₁ : C₂) = r' * r'
            rw [h1]
            change f g₀₁.1 = f r * f r
            rw [hg₀₁_eq, f.map_sq]
        | inr χ =>
            have h1 := fW.unop_inr_of_toMulEquivSum hsum g₀₁
            change ((χ g₀₁).unop⁻¹ : W₂).1 = Loop.leftInv r' * Loop.leftInv r'
            have hinv : ∀ z : W₂, (z⁻¹ : W₂).1 = Loop.leftInv z.1 := fun z ↦
              Loop.leftInv_eq_iff.mpr (congrArg Subtype.val (inv_mul_cancel z))
            rw [hinv, h1]
            change Loop.leftInv (f g₀₁.1) = Loop.leftInv (f r) * Loop.leftInv (f r)
            rw [hg₀₁_eq, f.map_sq, hM₂.hasInverseProperty.leftInv_mul_rev]
      have hC₁C₂ : Nonempty (C₁ ≃* C₂) := by
        let eC : Loop.CheinLoop W₁ hV4₁ g₀₁ ≃* Loop.CheinLoop W₂ hV4₂ (ψ g₀₁) :=
          Loop.CheinLoop.ofMulEquiv ψ hV4₁ hV4₂ g₀₁
        have heq_loop : g₀₂ = ψ g₀₁ := hψ_g₀.symm
        let e_eq : Loop.CheinLoop W₂ hV4₂ (ψ g₀₁) ≃* Loop.CheinLoop W₂ hV4₂ g₀₂ :=
          { toFun := fun x ↦ ⟨x.fst, x.snd⟩
            invFun := fun x ↦ ⟨x.fst, x.snd⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl
            map_mul' := fun x y ↦ by
              rcases x with ⟨a, (_ | _)⟩ <;> rcases y with ⟨b, (_ | _)⟩ <;>
                simp [Loop.CheinLoop.mul_false_false, Loop.CheinLoop.mul_false_true,
                  Loop.CheinLoop.mul_true_false, Loop.CheinLoop.mul_true_true, heq_loop] }
        exact ⟨eW₁.symm.trans (eC.trans (e_eq.trans eW₂))⟩
      obtain ⟨eC⟩ := hC₁C₂
      exact ⟨e₁.trans (eC.trans e₂.symm)⟩

end HalfIsoRigidity

end Papers.arxiv_2509_04068
