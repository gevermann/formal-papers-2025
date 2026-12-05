module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoma Sin'ya, Takao Yuyama,
   "Measure-Theoretic Aspects of Star-Free and Group Languages", arXiv:2506.14134,
   https://arxiv.org/abs/2506.14134. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14134.ProfiniteDuality
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nilpotent and Solvable Group Hierarchies (arXiv:2506.14134)

This module formalizes Section 2.3, Corollary 5.2 (`cor:strict-nilp-solv`), and the entire
Appendix A (`sec:appendix`) of Sin'ya and Yuyama,
*Measure-Theoretic Aspects of Star-Free and Group Languages* (`arXiv:2506.14134`), all proved
unconditionally under standard Lean axioms:

- Local variety proofs for `groupLang`, `gnilLe α n`, and `gsolLe α n`, and equality at `n = 1`:
  `gnilLe α 1 = commGroupLang α` and `gsolLe α 1 = commGroupLang α`.
- **Lemma A.1 (`lem:two-gen-nilpotent`)**: for `n ≥ 1`, `DihedralGroup (2^n)` is a two-generated
  finite nilpotent group of class `n`.
- **Theorem A.3 (`thm:embed-solvable`, Neumann–Neumann 1959, Theorem 5.6)**: every finite solvable
  group of derived length `n` embeds into a two-generated finite solvable group of derived length
  at most `n + 2` (proved via the double wreath product and a base-3 Sidon set).
- **Lemma A.4 (`lem:solvable-length-n`, Rose 9.23 Corollary)**: for `n ≥ 1`, there exists a finite
  solvable group of derived length `n` (proved via iterated `(G × G) ⋊ C₂`).
- **Lemma A.5 (`lem:solvable-reduce`)**: if `G` is solvable of derived length `n + 1`, then
  `G ⧸ derivedSeries G n` is solvable of derived length `n`.
- **Lemma A.2 (`lem:two-gen-solvable`)**: for `n ≥ 1`, there exists a two-generated finite solvable
  group of derived length `n`.
- **Lemma A.6 (`lem:WP-synt`)**: the syntactic monoid of the word problem `η⁻¹(1)` for a
  surjective morphism `η : A* →* G` onto a group `G` is isomorphic to `G`.
- **Proposition 2.13 (`prop:strict`)**: for `|A| ≥ 2` and `n ≥ 1`,
  `Gnil_A^{≤ n} ⊂ Gnil_A^{≤ n+1}` and `Gsol_A^{≤ n} ⊂ Gsol_A^{≤ n+1}`.
- **Corollary 5.2 (`cor:strict-nilp-solv`)**: for `|A| ≥ 2` and `n ≥ 1`,
  `RExt(Gnil_A^{≤ n}) ⊂ RExt(Gnil_A^{≤ n+1}) ⊂ RExt(G_A)` and
  `RExt(Gsol_A^{≤ n}) ⊂ RExt(Gsol_A^{≤ n+1}) ⊂ RExt(G_A)`.
-/

public section

namespace Papers.arxiv_2506_14134

open scoped commutatorElement

private theorem commutator_eq_bot_of_commGroup {A : Type*} [CommGroup A] :
    commutator A = ⊥ := by
  change ⁅(⊤ : Subgroup A), (⊤ : Subgroup A)⁆ = ⊥
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro a _ b _
  exact mul_comm b a

private def submonoidAsSubgroup {G : Type*} [Group G] [Finite G] (S : Submonoid G) :
    Subgroup G where
  toSubmonoid := S
  inv_mem' := by
    intro x hx
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite x)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have hinv : x⁻¹ = x ^ m := by
      apply mul_left_cancel (a := x)
      rw [mul_inv_cancel, ← pow_succ', hpow]
    rw [hinv]
    exact S.pow_mem hx m

/-! ### 1. Basic nilpotency-class and derived-length inheritance lemmas -/

/-- A group `G` is two-generated if there exist `a, b ∈ G` with `Subgroup.closure {a, b} = ⊤`. -/
def IsTwoGenerated (G : Type*) [Group G] : Prop :=
  ∃ a b : G, Subgroup.closure ({a, b} : Set G) = ⊤

/-- Characterization of `IsTwoGenerated`. -/
theorem isTwoGenerated_iff {G : Type*} [Group G] :
    IsTwoGenerated G ↔ ∃ a b : G, Subgroup.closure ({a, b} : Set G) = ⊤ :=
  Iff.rfl

private theorem isTwoGenerated_of_surjective {G H : Type*} [Group G] [Group H]
    {f : G →* H} (hf : Function.Surjective f) (hG : IsTwoGenerated G) :
    IsTwoGenerated H := by
  obtain ⟨a, b, hab⟩ := hG
  refine ⟨f a, f b, ?_⟩
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := hf y
  have hx : x ∈ Subgroup.closure ({a, b} : Set G) := hab.symm ▸ Subgroup.mem_top x
  have himg : f x ∈ (Subgroup.closure ({a, b} : Set G)).map f := ⟨x, hx, rfl⟩
  rw [MonoidHom.map_closure, Set.image_pair] at himg
  exact himg

private theorem inl_commutator {N A : Type*} [Group N] [Group A] {φ : A →* MulAut N}
    (x y : N) :
    ⁅(SemidirectProduct.inl x : N ⋊[φ] A), (SemidirectProduct.inl y : N ⋊[φ] A)⁆ =
      SemidirectProduct.inl ⁅x, y⁆ := by
  rw [commutatorElement_def, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]

private theorem nilpotencyClass_prod_le {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Group.IsNilpotent G₁] [Group.IsNilpotent G₂] :
    Group.nilpotencyClass (G₁ × G₂) ≤
      max (Group.nilpotencyClass G₁) (Group.nilpotencyClass G₂) := by
  rw [← Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le]
  set k := max (Group.nilpotencyClass G₁) (Group.nilpotencyClass G₂)
  have h1 : Subgroup.upperCentralSeries G₁ k = ⊤ :=
    Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr (le_max_left _ _)
  have h2 : Subgroup.upperCentralSeries G₂ k = ⊤ :=
    Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr (le_max_right _ _)
  have hprod : ∀ m : ℕ, ∀ x : G₁ × G₂,
      x.1 ∈ Subgroup.upperCentralSeries G₁ m → x.2 ∈ Subgroup.upperCentralSeries G₂ m →
      x ∈ Subgroup.upperCentralSeries (G₁ × G₂) m := by
    intro m
    induction m with
    | zero =>
      intro x hx1 hx2
      rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot] at hx1 hx2 ⊢
      exact Prod.ext hx1 hx2
    | succ m ih =>
      intro x hx1 hx2
      rw [Subgroup.mem_upperCentralSeries_succ_iff] at hx1 hx2 ⊢
      intro y
      exact ih ⁅x, y⁆ (hx1 y.1) (hx2 y.2)
  rw [eq_top_iff]
  intro x _
  exact hprod k x (h1.symm ▸ Subgroup.mem_top x.1) (h2.symm ▸ Subgroup.mem_top x.2)

private theorem derivedLength_le_of_injective {G H : Type*} [Group G] [Group H]
    {f : G →* H} (hf : Function.Injective f) [Group.IsSolvable H] :
    let _ : Group.IsSolvable G := Group.isSolvable_of_isSolvable_injective hf
    derivedLength G ≤ derivedLength H := by
  have _ : Group.IsSolvable G := Group.isSolvable_of_isSolvable_injective hf
  rw [← derivedSeries_eq_bot_iff_derivedLength_le]
  rw [eq_bot_iff]
  intro g hg
  have hmap : f g ∈ (Subgroup.derivedSeries G (derivedLength H)).map f := ⟨g, hg, rfl⟩
  have hle := Subgroup.map_derivedSeries_le_derivedSeries f (derivedLength H) hmap
  rw [derivedSeries_derivedLength H, Subgroup.mem_bot] at hle
  exact Subgroup.mem_bot.mpr (hf (hle.trans (map_one f).symm))

private theorem derivedLength_le_of_surjective {G H : Type*} [Group G] [Group H]
    {f : G →* H} (hf : Function.Surjective f) [Group.IsSolvable G] :
    let _ : Group.IsSolvable H := Group.isSolvable_of_surjective hf
    derivedLength H ≤ derivedLength G := by
  have _ : Group.IsSolvable H := Group.isSolvable_of_surjective hf
  rw [← derivedSeries_eq_bot_iff_derivedLength_le]
  rw [← Subgroup.map_derivedSeries_eq hf (derivedLength G), derivedSeries_derivedLength G]
  exact Subgroup.map_bot f

private theorem derivedLength_prod_le {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Group.IsSolvable G₁] [Group.IsSolvable G₂] :
    derivedLength (G₁ × G₂) ≤ max (derivedLength G₁) (derivedLength G₂) := by
  rw [← derivedSeries_eq_bot_iff_derivedLength_le, eq_bot_iff]
  set k := max (derivedLength G₁) (derivedLength G₂)
  intro x hx
  have h1 := Subgroup.map_derivedSeries_le_derivedSeries (MonoidHom.fst G₁ G₂) k ⟨x, hx, rfl⟩
  have h2 := Subgroup.map_derivedSeries_le_derivedSeries (MonoidHom.snd G₁ G₂) k ⟨x, hx, rfl⟩
  have hb1 : Subgroup.derivedSeries G₁ k = ⊥ :=
    derivedSeries_eq_bot_iff_derivedLength_le.mpr (le_max_left _ _)
  have hb2 : Subgroup.derivedSeries G₂ k = ⊥ :=
    derivedSeries_eq_bot_iff_derivedLength_le.mpr (le_max_right _ _)
  rw [hb1, Subgroup.mem_bot] at h1
  rw [hb2, Subgroup.mem_bot] at h2
  exact Subgroup.mem_bot.mpr (Prod.ext h1 h2)

private theorem isSolvable_pi_const {ι G : Type*} [Group G] [hG : Group.IsSolvable G] :
    Group.IsSolvable (ι → G) := by
  refine ⟨⟨derivedLength G, ?_⟩⟩
  rw [eq_bot_iff]
  intro f hf
  rw [Subgroup.mem_bot]
  funext i
  have hi := Subgroup.map_derivedSeries_le_derivedSeries
    (Pi.evalMonoidHom (fun _ : ι ↦ G) i) (derivedLength G) ⟨f, hf, rfl⟩
  rw [derivedSeries_derivedLength G, Subgroup.mem_bot] at hi
  exact hi

private theorem derivedLength_pi_const_le {ι G : Type*} [Group G] [Group.IsSolvable G] :
    let _ : Group.IsSolvable (ι → G) := isSolvable_pi_const
    derivedLength (ι → G) ≤ derivedLength G := by
  have _ : Group.IsSolvable (ι → G) := isSolvable_pi_const
  rw [← derivedSeries_eq_bot_iff_derivedLength_le, eq_bot_iff]
  intro f hf
  rw [Subgroup.mem_bot]
  funext i
  have hi := Subgroup.map_derivedSeries_le_derivedSeries
    (Pi.evalMonoidHom (fun _ : ι ↦ G) i) (derivedLength G) ⟨f, hf, rfl⟩
  rw [derivedSeries_derivedLength G, Subgroup.mem_bot] at hi
  exact hi

private theorem derivedSeries_semidirect_le_map_inl {N A : Type*} [Group N] [CommGroup A]
    (φ : A →* MulAut N) (k : ℕ) :
    Subgroup.derivedSeries (N ⋊[φ] A) (k + 1) ≤
      (Subgroup.derivedSeries N k).map SemidirectProduct.inl := by
  induction k with
  | zero =>
    rw [Subgroup.derivedSeries_zero]
    intro x hx
    have hmap : SemidirectProduct.rightHom x ∈ Subgroup.derivedSeries A 1 :=
      Subgroup.map_derivedSeries_le_derivedSeries SemidirectProduct.rightHom 1 ⟨x, hx, rfl⟩
    have hA1 : Subgroup.derivedSeries A 1 = ⊥ := by
      rw [Subgroup.derivedSeries_one]
      exact commutator_eq_bot_of_commGroup
    rw [hA1, Subgroup.mem_bot] at hmap
    have hker : x ∈ SemidirectProduct.rightHom.ker := hmap
    rw [← SemidirectProduct.range_inl_eq_ker_rightHom] at hker
    obtain ⟨n, rfl⟩ := hker
    exact ⟨n, Subgroup.mem_top n, rfl⟩
  | succ k ih =>
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ]
    refine le_trans (Subgroup.commutator_mono ih ih) ?_
    rw [Subgroup.commutator_le]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine ⟨⁅a, b⁆, Subgroup.commutator_mem_commutator ha hb, ?_⟩
    simp only [commutatorElement_def, map_mul, map_inv]

private theorem isSolvable_semidirect_comm {N A : Type*} [Group N] [CommGroup A]
    [Group.IsSolvable N] (φ : A →* MulAut N) :
    Group.IsSolvable (N ⋊[φ] A) := by
  refine ⟨⟨derivedLength N + 1, ?_⟩⟩
  rw [eq_bot_iff]
  have hle := derivedSeries_semidirect_le_map_inl φ (derivedLength N)
  rw [derivedSeries_derivedLength N, Subgroup.map_bot] at hle
  exact hle

private theorem derivedLength_semidirect_comm_le {N A : Type*} [Group N] [CommGroup A]
    [Group.IsSolvable N] (φ : A →* MulAut N) :
    let _ : Group.IsSolvable (N ⋊[φ] A) := isSolvable_semidirect_comm φ
    derivedLength (N ⋊[φ] A) ≤ derivedLength N + 1 := by
  have _ : Group.IsSolvable (N ⋊[φ] A) := isSolvable_semidirect_comm φ
  rw [← derivedSeries_eq_bot_iff_derivedLength_le, eq_bot_iff]
  have hle := derivedSeries_semidirect_le_map_inl φ (derivedLength N)
  rw [derivedSeries_derivedLength N, Subgroup.map_bot] at hle
  exact hle

/-! ### 2. Local variety properties and `n = 1` identities (Section 2.3) -/

/-- `G_A` is a local variety of regular languages. -/
theorem groupLang_isLocalVariety (α : Type) : IsLocalVariety (groupLang α) := by
  rw [isLocalVariety_iff]
  refine ⟨fun _ h ↦ isRegular_of_mem_groupLang h, ?_, ?_⟩
  · rw [isBoolClosed_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_groupLang_iff]
      exact ⟨Unit, inferInstance, inferInstance, recognizes_iff.mpr ⟨1, ∅, rfl⟩⟩
    · intro L hL
      rw [mem_groupLang_iff] at hL ⊢
      obtain ⟨G, _, _, hrec⟩ := hL
      exact ⟨G, inferInstance, inferInstance, recognizes_compl hrec⟩
    · intro L₁ hL₁ L₂ hL₂
      rw [mem_groupLang_iff] at hL₁ hL₂ ⊢
      obtain ⟨G₁, _, _, hrec₁⟩ := hL₁
      obtain ⟨G₂, _, _, hrec₂⟩ := hL₂
      exact ⟨G₁ × G₂, inferInstance, inferInstance, recognizes_add hrec₁ hrec₂⟩
  · intro L hL u
    rw [mem_groupLang_iff] at hL
    obtain ⟨G, _, _, hrec⟩ := hL
    rw [mem_groupLang_iff, mem_groupLang_iff]
    exact ⟨⟨G, inferInstance, inferInstance, recognizes_leftQuotient hrec u⟩,
      ⟨G, inferInstance, inferInstance, recognizes_rightQuotient hrec u⟩⟩

/-- `Gnil_A^{≤ n}` is a local variety of regular languages (Section 2.3). -/
theorem gnilLe_isLocalVariety (α : Type) (n : ℕ) : IsLocalVariety (gnilLe α n) := by
  rw [isLocalVariety_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro L hL
    rw [mem_gnilLe_iff] at hL
    obtain ⟨G, _, _, _, _, hrec⟩ := hL
    exact isRegular_of_recognizes hrec
  · rw [isBoolClosed_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_gnilLe_iff]
      refine ⟨Unit, inferInstance, inferInstance, inferInstance, ?_,
        recognizes_iff.mpr ⟨1, ∅, rfl⟩⟩
      have h0 : Group.nilpotencyClass Unit ≤ 0 := by
        rw [← Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le, eq_top_iff]
        intro x _
        rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot]
      omega
    · intro L hL
      rw [mem_gnilLe_iff] at hL ⊢
      obtain ⟨G, _, _, _, hcl, hrec⟩ := hL
      exact ⟨G, inferInstance, inferInstance, inferInstance, hcl, recognizes_compl hrec⟩
    · intro L₁ hL₁ L₂ hL₂
      rw [mem_gnilLe_iff] at hL₁ hL₂ ⊢
      obtain ⟨G₁, _, _, _, hcl₁, hrec₁⟩ := hL₁
      obtain ⟨G₂, _, _, _, hcl₂, hrec₂⟩ := hL₂
      exact ⟨G₁ × G₂, inferInstance, inferInstance, inferInstance,
        le_trans nilpotencyClass_prod_le (max_le hcl₁ hcl₂), recognizes_add hrec₁ hrec₂⟩
  · intro L hL u
    rw [mem_gnilLe_iff] at hL
    obtain ⟨G, _, _, _, hcl, hrec⟩ := hL
    rw [mem_gnilLe_iff, mem_gnilLe_iff]
    exact ⟨⟨G, inferInstance, inferInstance, inferInstance, hcl, recognizes_leftQuotient hrec u⟩,
      ⟨G, inferInstance, inferInstance, inferInstance, hcl, recognizes_rightQuotient hrec u⟩⟩

/-- `Gsol_A^{≤ n}` is a local variety of regular languages (Section 2.3). -/
theorem gsolLe_isLocalVariety (α : Type) (n : ℕ) : IsLocalVariety (gsolLe α n) := by
  rw [isLocalVariety_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro L hL
    rw [mem_gsolLe_iff] at hL
    obtain ⟨G, _, _, _, _, hrec⟩ := hL
    exact isRegular_of_recognizes hrec
  · rw [isBoolClosed_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_gsolLe_iff]
      refine ⟨Unit, inferInstance, inferInstance, inferInstance, ?_,
        recognizes_iff.mpr ⟨1, ∅, rfl⟩⟩
      have h0 : derivedLength Unit ≤ 0 := by
        rw [← derivedSeries_eq_bot_iff_derivedLength_le, eq_bot_iff]
        intro x _
        exact Subgroup.mem_bot.mpr (Subsingleton.elim x 1)
      omega
    · intro L hL
      rw [mem_gsolLe_iff] at hL ⊢
      obtain ⟨G, _, _, _, hdl, hrec⟩ := hL
      exact ⟨G, inferInstance, inferInstance, inferInstance, hdl, recognizes_compl hrec⟩
    · intro L₁ hL₁ L₂ hL₂
      rw [mem_gsolLe_iff] at hL₁ hL₂ ⊢
      obtain ⟨G₁, _, _, _, hdl₁, hrec₁⟩ := hL₁
      obtain ⟨G₂, _, _, _, hdl₂, hrec₂⟩ := hL₂
      exact ⟨G₁ × G₂, inferInstance, inferInstance, inferInstance,
        le_trans derivedLength_prod_le (max_le hdl₁ hdl₂), recognizes_add hrec₁ hrec₂⟩
  · intro L hL u
    rw [mem_gsolLe_iff] at hL
    obtain ⟨G, _, _, _, hdl, hrec⟩ := hL
    rw [mem_gsolLe_iff, mem_gsolLe_iff]
    exact ⟨⟨G, inferInstance, inferInstance, inferInstance, hdl, recognizes_leftQuotient hrec u⟩,
      ⟨G, inferInstance, inferInstance, inferInstance, hdl, recognizes_rightQuotient hrec u⟩⟩

/-- Every nilpotent group language is a group language. -/
theorem gnilLe_subset_groupLang (α : Type) (n : ℕ) : gnilLe α n ⊆ groupLang α := by
  intro L hL
  rw [mem_gnilLe_iff] at hL
  rw [mem_groupLang_iff]
  obtain ⟨G, _, _, _, _, hrec⟩ := hL
  exact ⟨G, inferInstance, inferInstance, hrec⟩

/-- Every solvable group language is a group language. -/
theorem gsolLe_subset_groupLang (α : Type) (n : ℕ) : gsolLe α n ⊆ groupLang α := by
  intro L hL
  rw [mem_gsolLe_iff] at hL
  rw [mem_groupLang_iff]
  obtain ⟨G, _, _, _, _, hrec⟩ := hL
  exact ⟨G, inferInstance, inferInstance, hrec⟩

/-- `Gnil_A^{≤ 1} = Gcom_A` (Section 2.3). -/
theorem gnilLe_one_eq_commGroupLang (α : Type) : gnilLe α 1 = commGroupLang α := by
  apply Set.Subset.antisymm
  · intro L hL
    rw [mem_gnilLe_iff] at hL
    rw [mem_commGroupLang_iff]
    obtain ⟨G, _, _, _, hcl, hrec⟩ := hL
    let _ : CommGroup G := commGroupOfNilpotencyClass hcl
    exact ⟨G, inferInstance, inferInstance, hrec⟩
  · intro L hL
    rw [mem_commGroupLang_iff] at hL
    rw [mem_gnilLe_iff]
    obtain ⟨G, _, _, hrec⟩ := hL
    refine ⟨G, inferInstance, inferInstance, inferInstance, ?_, hrec⟩
    rw [← Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le,
      Subgroup.upperCentralSeries_one, eq_top_iff]
    intro x _
    rw [Subgroup.mem_center_iff]
    intro y
    exact mul_comm y x

/-- `Gsol_A^{≤ 1} = Gcom_A` (Section 2.3). -/
theorem gsolLe_one_eq_commGroupLang (α : Type) : gsolLe α 1 = commGroupLang α := by
  apply Set.Subset.antisymm
  · intro L hL
    rw [mem_gsolLe_iff] at hL
    rw [mem_commGroupLang_iff]
    obtain ⟨G, gG, _, _, hdl, hrec⟩ := hL
    have hbot : Subgroup.derivedSeries G 1 = ⊥ :=
      derivedSeries_eq_bot_iff_derivedLength_le.mpr hdl
    rw [Subgroup.derivedSeries_one] at hbot
    have hcomm : ∀ a b : G, a * b = b * a := by
      intro a b
      have hmem : ⁅a, b⁆ ∈ commutator G :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      rw [hbot, Subgroup.mem_bot, commutatorElement_def] at hmem
      have h1 := congrArg (· * (b * a)) hmem
      simpa [mul_assoc] using h1
    let cG : CommGroup G := { gG with mul_comm := hcomm }
    exact ⟨G, cG, inferInstance, hrec⟩
  · intro L hL
    rw [mem_commGroupLang_iff] at hL
    rw [mem_gsolLe_iff]
    obtain ⟨G, _, _, hrec⟩ := hL
    refine ⟨G, inferInstance, inferInstance, inferInstance, ?_, hrec⟩
    rw [← derivedSeries_eq_bot_iff_derivedLength_le, Subgroup.derivedSeries_one]
    exact commutator_eq_bot_of_commGroup

/-! ### 3. Lemma A.1 (`lem:two-gen-nilpotent`): Dihedral groups `D_{2^{n+1}}` -/

private theorem dihedral_isTwoGenerated (m : ℕ) [NeZero m] :
    IsTwoGenerated (DihedralGroup m) := by
  refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hr_mem : DihedralGroup.r (1 : ZMod m) ∈
      Subgroup.closure ({DihedralGroup.r 1, DihedralGroup.sr 0} : Set (DihedralGroup m)) :=
    Subgroup.subset_closure (Or.inl rfl)
  have hsr_mem : DihedralGroup.sr (0 : ZMod m) ∈
      Subgroup.closure ({DihedralGroup.r 1, DihedralGroup.sr 0} : Set (DihedralGroup m)) :=
    Subgroup.subset_closure (Or.inr rfl)
  have hall_r : ∀ i : ZMod m, DihedralGroup.r i ∈
      Subgroup.closure ({DihedralGroup.r 1, DihedralGroup.sr 0} : Set (DihedralGroup m)) := by
    intro i
    have hi : DihedralGroup.r i = DihedralGroup.r (1 : ZMod m) ^ i.val := by
      rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
    rw [hi]
    exact Subgroup.pow_mem _ hr_mem _
  cases x with
  | r i => exact hall_r i
  | sr i =>
    have hmul : DihedralGroup.sr i = DihedralGroup.sr 0 * DihedralGroup.r i := by
      rw [DihedralGroup.sr_mul_r, zero_add]
    rw [hmul]
    exact Subgroup.mul_mem _ hsr_mem (hall_r i)

private theorem upperCentralSeries_comap_of_ker_eq_center {G H : Type*} [Group G] [Group H]
    (π : G →* H) (hsurj : Function.Surjective π) (hker : π.ker = Subgroup.center G) (k : ℕ) :
    Subgroup.upperCentralSeries G (k + 1) = (Subgroup.upperCentralSeries H k).comap π := by
  induction k with
  | zero =>
    rw [Subgroup.upperCentralSeries_one, Subgroup.upperCentralSeries_zero, ← hker]
    ext x
    simp [MonoidHom.mem_ker]
  | succ k ih =>
    ext x
    rw [Subgroup.mem_upperCentralSeries_succ_iff, Subgroup.mem_comap,
      Subgroup.mem_upperCentralSeries_succ_iff]
    constructor
    · intro hx z
      obtain ⟨y, rfl⟩ := hsurj z
      have hxy := hx y
      rw [ih, Subgroup.mem_comap] at hxy
      simpa only [commutatorElement_def, map_mul, map_inv] using hxy
    · intro hx y
      rw [ih, Subgroup.mem_comap]
      simpa only [commutatorElement_def, map_mul, map_inv] using hx (π y)

private def dihedralQuotHom (n : ℕ) :
    DihedralGroup (2 ^ (n + 1)) →* DihedralGroup (2 ^ n) :=
  let hdiv : 2 ^ n ∣ 2 ^ (n + 1) := ⟨2, by ring⟩
  let q := ZMod.castHom hdiv (ZMod (2 ^ n))
  { toFun := fun x ↦ match x with
      | DihedralGroup.r i => DihedralGroup.r (q i)
      | DihedralGroup.sr i => DihedralGroup.sr (q i)
    map_one' := by
      change DihedralGroup.r (q 0) = DihedralGroup.r 0
      rw [map_zero]
    map_mul' := fun x y ↦ by
      cases x <;> cases y <;>
        simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
          DihedralGroup.sr_mul_sr, map_add, map_sub] }

private theorem dihedralQuotHom_surjective (n : ℕ) :
    Function.Surjective (dihedralQuotHom n) := by
  have hdiv : 2 ^ n ∣ 2 ^ (n + 1) := ⟨2, by ring⟩
  have hq : Function.Surjective (ZMod.castHom hdiv (ZMod (2 ^ n))) :=
    ZMod.castHom_surjective hdiv
  intro y
  cases y with
  | r j =>
    obtain ⟨i, rfl⟩ := hq j
    exact ⟨DihedralGroup.r i, rfl⟩
  | sr j =>
    obtain ⟨i, rfl⟩ := hq j
    exact ⟨DihedralGroup.sr i, rfl⟩

private theorem dihedralQuotHom_ker (n : ℕ) (hn : 1 ≤ n) :
    (dihedralQuotHom n).ker = Subgroup.center (DihedralGroup (2 ^ (n + 1))) := by
  have heven : Even (2 ^ (n + 1)) := ⟨2 ^ n, by ring⟩
  have hne2 : 2 ^ (n + 1) ≠ 2 := by
    have h4 : 4 ≤ 2 ^ (n + 1) := by
      have h1 : 2 ^ 2 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  rw [DihedralGroup.center_eq_closure_of_even_ne_two heven hne2]
  have hhalf : 2 ^ (n + 1) / 2 = 2 ^ n := by
    rw [pow_succ, Nat.mul_div_cancel _ (by omega)]
  rw [hhalf]
  have hdiv : 2 ^ n ∣ 2 ^ (n + 1) := ⟨2, by ring⟩
  have _ : NeZero (2 ^ (n + 1)) := ⟨by positivity⟩
  have _ : NeZero (2 ^ n) := ⟨by positivity⟩
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]
  cases x with
  | sr i =>
    constructor
    · intro h
      change DihedralGroup.sr _ = DihedralGroup.r 0 at h
      cases h
    · rintro ⟨k, hk⟩
      rw [DihedralGroup.r_zpow] at hk
      cases hk
  | r i =>
    change DihedralGroup.r (ZMod.castHom hdiv (ZMod (2 ^ n)) i) = DihedralGroup.r 0 ↔
      ∃ k : ℤ, DihedralGroup.r ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) ^ k = DihedralGroup.r i
    constructor
    · intro h
      have hq0 : ZMod.castHom hdiv (ZMod (2 ^ n)) i = 0 := DihedralGroup.r.inj h
      have hval_cast : ((i.val : ℕ) : ZMod (2 ^ n)) = 0 := by
        simpa [ZMod.natCast_zmod_val] using hq0
      have hdvd : 2 ^ n ∣ i.val := (ZMod.natCast_eq_zero_iff i.val (2 ^ n)).mp hval_cast
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨(c : ℤ), ?_⟩
      rw [DihedralGroup.r_zpow]
      congr 1
      have hmul : ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) * (c : ZMod (2 ^ (n + 1))) =
          ((2 ^ n * c : ℕ) : ZMod (2 ^ (n + 1))) := by push_cast; rfl
      simp only [Int.cast_natCast, hmul, ← hc, ZMod.natCast_zmod_val]
    · rintro ⟨k, hk⟩
      rw [DihedralGroup.r_zpow] at hk
      have hi : ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) * (k : ZMod (2 ^ (n + 1))) = i :=
        DihedralGroup.r.inj hk
      congr 1
      rw [← hi, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

private theorem dihedral_nilpotent_and_class (n : ℕ) (hn : 1 ≤ n) :
    ∃ _ : Group.IsNilpotent (DihedralGroup (2 ^ n)),
      Group.nilpotencyClass (DihedralGroup (2 ^ n)) = n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [pow_one]
    have hcomm : IsMulCommutative (DihedralGroup 2) :=
      DihedralGroup.commutative_iff.mpr (Or.inr rfl)
    have _ : Group.IsNilpotent (DihedralGroup 2) := inferInstance
    refine ⟨inferInstance, ?_⟩
    have hle : Group.nilpotencyClass (DihedralGroup 2) ≤ 1 := by
      rw [← Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le,
        Subgroup.upperCentralSeries_one, eq_top_iff]
      intro x _
      rw [Subgroup.mem_center_iff]
      intro y
      exact hcomm.is_comm.comm y x
    have hne0 : Group.nilpotencyClass (DihedralGroup 2) ≠ 0 := by
      intro h0
      have htop : Subgroup.upperCentralSeries (DihedralGroup 2) 0 = ⊤ :=
        Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr (le_of_eq h0)
      rw [Subgroup.upperCentralSeries_zero] at htop
      have hsr : DihedralGroup.sr (0 : ZMod 2) ∈ (⊥ : Subgroup (DihedralGroup 2)) :=
        htop.symm ▸ Subgroup.mem_top _
      rw [Subgroup.mem_bot] at hsr
      exact absurd hsr (by decide)
    exact le_antisymm hle (Nat.pos_of_ne_zero hne0)
  | succ k hk ih =>
    obtain ⟨hN_k, hcl_k⟩ := ih
    have hucs : ∀ j : ℕ, Subgroup.upperCentralSeries (DihedralGroup (2 ^ (k + 1))) (j + 1) =
        (Subgroup.upperCentralSeries (DihedralGroup (2 ^ k)) j).comap (dihedralQuotHom k) :=
      upperCentralSeries_comap_of_ker_eq_center (dihedralQuotHom k)
        (dihedralQuotHom_surjective k) (dihedralQuotHom_ker k hk)
    have htop_k1 : Subgroup.upperCentralSeries (DihedralGroup (2 ^ (k + 1))) (k + 1) = ⊤ := by
      have hk_top : Subgroup.upperCentralSeries (DihedralGroup (2 ^ k)) k = ⊤ :=
        Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr (le_of_eq hcl_k)
      rw [hucs k, hk_top, Subgroup.comap_top]
    have hN_k1 : Group.IsNilpotent (DihedralGroup (2 ^ (k + 1))) := ⟨⟨k + 1, htop_k1⟩⟩
    refine ⟨hN_k1, ?_⟩
    have hle : Group.nilpotencyClass (DihedralGroup (2 ^ (k + 1))) ≤ k + 1 :=
      Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp htop_k1
    have hnot_le : ¬ Group.nilpotencyClass (DihedralGroup (2 ^ (k + 1))) ≤ k := by
      intro hle_k
      have htop_k : Subgroup.upperCentralSeries (DihedralGroup (2 ^ (k + 1))) k = ⊤ :=
        Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr hle_k
      obtain ⟨k', hk'⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
      subst hk'
      rw [hucs k'] at htop_k
      have htop_prev : Subgroup.upperCentralSeries (DihedralGroup (2 ^ (k' + 1))) k' = ⊤ := by
        rw [eq_top_iff]
        intro y _
        obtain ⟨x, rfl⟩ := dihedralQuotHom_surjective (k' + 1) y
        exact (Subgroup.mem_comap).mp (htop_k.symm ▸ Subgroup.mem_top x)
      have hle_prev : Group.nilpotencyClass (DihedralGroup (2 ^ (k' + 1))) ≤ k' :=
        Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp htop_prev
      omega
    omega

/-- **Lemma A.1 (`lem:two-gen-nilpotent`)**: for every `n ≥ 1`, there exists a two-generated finite
nilpotent group of class `n` (namely `DihedralGroup (2^n)` of order `2^(n+1)`). -/
theorem exists_twoGen_finite_nilpotent_class {n : ℕ} (hn : 1 ≤ n) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : Group.IsNilpotent G),
      IsTwoGenerated G ∧ Group.nilpotencyClass G = n := by
  have _ : NeZero (2 ^ n) := ⟨by positivity⟩
  obtain ⟨hN, hcl⟩ := dihedral_nilpotent_and_class n hn
  exact ⟨DihedralGroup (2 ^ n), inferInstance, inferInstance, hN,
    dihedral_isTwoGenerated (2 ^ n), hcl⟩

/-! ### 4. Lemma A.4 (`lem:solvable-length-n`), Theorem A.3 (`thm:embed-solvable`),
Lemma A.5 (`lem:solvable-reduce`), and Lemma A.2 (`lem:two-gen-solvable`) -/

private def swapProdAut (G : Type*) [Group G] :
    Multiplicative (ZMod 2) →* MulAut (G × G) where
  toFun c :=
    if Multiplicative.toAdd c = 0 then 1
    else
      { toFun := fun p ↦ (p.2, p.1)
        invFun := fun p ↦ (p.2, p.1)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
  map_one' := by simp
  map_mul' a b := by
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    have ha : Multiplicative.toAdd a = 0 ∨ Multiplicative.toAdd a = 1 := by
      fin_cases a <;> decide
    have hb : Multiplicative.toAdd b = 0 ∨ Multiplicative.toAdd b = 1 := by
      fin_cases b <;> decide
    ext ⟨x, y⟩
    · rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        simp [ha, hb, toAdd_mul, h2]
    · rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        simp [ha, hb, toAdd_mul, h2]

/-- **Lemma A.4 (`lem:solvable-length-n`, Rose 9.23 Corollary)**: for every `n ≥ 1`, there exists
a finite solvable group of derived length `n`. -/
theorem exists_finite_solvable_derivedLength {n : ℕ} (hn : 1 ≤ n) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : Group.IsSolvable G),
      derivedLength G = n := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, inferInstance, ?_⟩
    rw [derivedLength_eq_iff]
    refine ⟨?_, ?_⟩
    · rw [Subgroup.derivedSeries_one]
      exact commutator_eq_bot_of_commGroup
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [Subgroup.derivedSeries_zero]
      intro htop
      have h1 : Multiplicative.ofAdd (1 : ZMod 2) ∈ (⊥ : Subgroup (Multiplicative (ZMod 2))) :=
        htop ▸ Subgroup.mem_top _
      rw [Subgroup.mem_bot] at h1
      exact absurd h1 (by decide)
  | succ k hk ih =>
    obtain ⟨G, _, _, _, hlen_G⟩ := ih
    let H := (G × G) ⋊[swapProdAut G] Multiplicative (ZMod 2)
    have _ : Finite H := Finite.of_equiv ((G × G) × Multiplicative (ZMod 2))
      SemidirectProduct.equivProd.symm
    have _ : Group.IsSolvable H := isSolvable_semidirect_comm (swapProdAut G)
    have hle : derivedLength H ≤ k + 1 := by
      have h1 : derivedLength H ≤ derivedLength (G × G) + 1 :=
        derivedLength_semidirect_comm_le (swapProdAut G)
      have h2 := derivedLength_prod_le (G₁ := G) (G₂ := G)
      rw [hlen_G, max_self] at h2
      omega
    let D₁ : Subgroup (G × G) := (Subgroup.derivedSeries H 1).comap SemidirectProduct.inl
    let π₁ : D₁ →* G := (MonoidHom.fst G G).comp D₁.subtype
    have hπ₁_surj : Function.Surjective π₁ := by
      intro x
      let s : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
      have hcomm_mem : ⁅(SemidirectProduct.inl (x, (1 : G)) : H),
          (SemidirectProduct.inr s : H)⁆ ∈ Subgroup.derivedSeries H 1 := by
        rw [Subgroup.derivedSeries_one]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      have hcomm_eq : ⁅(SemidirectProduct.inl (x, (1 : G)) : H),
          (SemidirectProduct.inr s : H)⁆ = SemidirectProduct.inl (x, x⁻¹) := by
        have hstep : ⁅(SemidirectProduct.inl (x, (1 : G)) : H),
            (SemidirectProduct.inr s : H)⁆ =
            SemidirectProduct.inl ((x, (1 : G)) * swapProdAut G s (x, (1 : G))⁻¹) := by
          calc
            ⁅(SemidirectProduct.inl (x, (1 : G)) : H), (SemidirectProduct.inr s : H)⁆
                = SemidirectProduct.inl (x, (1 : G)) *
                    ((SemidirectProduct.inr s : H) * SemidirectProduct.inl (x, (1 : G))⁻¹ *
                      (SemidirectProduct.inr s⁻¹ : H)) := by
                  rw [commutatorElement_def, map_inv, map_inv]
                  simp only [mul_assoc]
            _ = SemidirectProduct.inl (x, (1 : G)) *
                    SemidirectProduct.inl (swapProdAut G s (x, (1 : G))⁻¹) := by
                  rw [← SemidirectProduct.inl_aut]
            _ = SemidirectProduct.inl ((x, (1 : G)) * swapProdAut G s (x, (1 : G))⁻¹) :=
                  (map_mul SemidirectProduct.inl _ _).symm
        rw [hstep]
        have hs1 : s ≠ 1 := by decide
        have hswap : swapProdAut G s ((x, (1 : G))⁻¹) = (1, x⁻¹) := by
          simp [swapProdAut, hs1]
        rw [hswap]
        simp
      rw [hcomm_eq] at hcomm_mem
      exact ⟨⟨(x, x⁻¹), hcomm_mem⟩, rfl⟩
    have hD₁_sub : ∀ j : ℕ, (Subgroup.derivedSeries D₁ j).map
        (SemidirectProduct.inl.comp D₁.subtype) ≤ Subgroup.derivedSeries H (j + 1) := by
      intro j
      induction j with
      | zero =>
        rw [Subgroup.derivedSeries_zero]
        rintro _ ⟨d, _, rfl⟩
        exact d.2
      | succ j ihj =>
        rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ]
        refine le_trans ?_ (Subgroup.commutator_mono ihj ihj)
        rw [Subgroup.map_le_iff_le_comap, Subgroup.commutator_le]
        intro a ha b hb
        rw [Subgroup.mem_comap]
        have ha' : (SemidirectProduct.inl a.1 : H) ∈
            (Subgroup.derivedSeries D₁ j).map
              ((SemidirectProduct.inl : G × G →* H).comp D₁.subtype) :=
          ⟨a, ha, rfl⟩
        have hb' : (SemidirectProduct.inl b.1 : H) ∈
            (Subgroup.derivedSeries D₁ j).map
              ((SemidirectProduct.inl : G × G →* H).comp D₁.subtype) :=
          ⟨b, hb, rfl⟩
        have hmem := Subgroup.commutator_mem_commutator ha' hb'
        simpa only [commutatorElement_def, MonoidHom.comp_apply, Subgroup.coe_subtype,
          Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv] using hmem
    have hne_bot : Subgroup.derivedSeries H k ≠ ⊥ := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hG_ne : Subgroup.derivedSeries G k' ≠ ⊥ :=
        (derivedLength_eq_iff.mp hlen_G).2 k' (Nat.lt_succ_self k')
      have hex_g : ∃ g ∈ Subgroup.derivedSeries G k', g ≠ 1 := by
        by_contra hall
        push Not at hall
        apply hG_ne
        rw [eq_bot_iff]
        intro g hg
        exact Subgroup.mem_bot.mpr (hall g hg)
      obtain ⟨g, hg_mem, hg_ne1⟩ := hex_g
      rw [← Subgroup.map_derivedSeries_eq hπ₁_surj k'] at hg_mem
      obtain ⟨d, hd_mem, hd_eq⟩ := hg_mem
      have hH_mem : SemidirectProduct.inl d.1 ∈ Subgroup.derivedSeries H (k' + 1) :=
        hD₁_sub k' ⟨d, hd_mem, rfl⟩
      intro hbot
      rw [hbot, Subgroup.mem_bot] at hH_mem
      have hd1 : d.1 = 1 := SemidirectProduct.inl_injective (hH_mem.trans (map_one _).symm)
      have hg1 : g = 1 := by
        rw [← hd_eq]
        change d.1.1 = 1
        rw [hd1]
        rfl
      exact hg_ne1 hg1
    refine ⟨H, inferInstance, inferInstance, inferInstance, ?_⟩
    have hgt : k < derivedLength H := by
      by_contra hle_k
      push Not at hle_k
      exact hne_bot (derivedSeries_eq_bot_iff_derivedLength_le.mpr hle_k)
    omega

/-- Shift action of `Multiplicative (ZMod r)` on `ZMod r → K` by `(c · f)(j) = f(j - c)`. -/
private def shiftAut {K : Type*} [Group K] (r : ℕ) :
    Multiplicative (ZMod r) →* MulAut (ZMod r → K) where
  toFun c :=
    { toFun := fun f j ↦ f (j - Multiplicative.toAdd c)
      invFun := fun f j ↦ f (j + Multiplicative.toAdd c)
      left_inv := fun f ↦ funext fun j ↦ by simp
      right_inv := fun f ↦ funext fun j ↦ by simp
      map_mul' := fun f g ↦ funext fun j ↦ rfl }
  map_one' := by
    ext f j
    change f (j - (0 : ZMod r)) = f j
    simp
  map_mul' a b := by
    ext f j
    change f (j - (Multiplicative.toAdd a + Multiplicative.toAdd b)) =
      f (j - Multiplicative.toAdd a - Multiplicative.toAdd b)
    rw [sub_sub]

private theorem pow_three_add_ne_pow_three {p q i : ℕ} : 3 ^ p ≠ 3 ^ q + 3 ^ i := by
  intro h
  rcases lt_trichotomy q i with hqi | rfl | hiq
  · have h3_le : 3 ^ q < 3 ^ p := by
      have : 0 < 3 ^ i := by positivity
      omega
    have hqp : q < p := (Nat.pow_lt_pow_iff_right (by omega : 1 < 3)).mp h3_le
    have h1 : 3 ^ p = 3 ^ q * 3 ^ (p - q) := by rw [← pow_add, Nat.add_sub_cancel' hqp.le]
    have h2 : 3 ^ i = 3 ^ q * 3 ^ (i - q) := by rw [← pow_add, Nat.add_sub_cancel' hqi.le]
    have h3 : 3 ^ q * 3 ^ (p - q) = 3 ^ q * (1 + 3 ^ (i - q)) := by
      rw [mul_add, mul_one, ← h1, ← h2]
      exact h
    have hcancel : 3 ^ (p - q) = 1 + 3 ^ (i - q) :=
      Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ q) h3
    have hmodL : 3 ^ (p - q) % 3 = 0 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p - q ≠ 0)
      rw [hd, pow_succ]
      omega
    have hmodR : (1 + 3 ^ (i - q)) % 3 = 1 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i - q ≠ 0)
      rw [hd, pow_succ]
      omega
    omega
  · have h3_le : 3 ^ q < 3 ^ p := by
      have : 0 < 3 ^ q := by positivity
      omega
    have hqp : q < p := (Nat.pow_lt_pow_iff_right (by omega : 1 < 3)).mp h3_le
    have h1 : 3 ^ p = 3 ^ q * 3 ^ (p - q) := by rw [← pow_add, Nat.add_sub_cancel' hqp.le]
    have h3 : 3 ^ q * 3 ^ (p - q) = 3 ^ q * 2 := by rw [← h1, h]; ring
    have hcancel : 3 ^ (p - q) = 2 :=
      Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ q) h3
    have hmodL : 3 ^ (p - q) % 3 = 0 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p - q ≠ 0)
      rw [hd, pow_succ]
      omega
    omega
  · have h3_le : 3 ^ i < 3 ^ p := by
      have : 0 < 3 ^ q := by positivity
      omega
    have hip : i < p := (Nat.pow_lt_pow_iff_right (by omega : 1 < 3)).mp h3_le
    have h1 : 3 ^ p = 3 ^ i * 3 ^ (p - i) := by rw [← pow_add, Nat.add_sub_cancel' hip.le]
    have h2 : 3 ^ q = 3 ^ i * 3 ^ (q - i) := by rw [← pow_add, Nat.add_sub_cancel' hiq.le]
    have h3 : 3 ^ i * 3 ^ (p - i) = 3 ^ i * (3 ^ (q - i) + 1) := by
      rw [mul_add, mul_one, ← h1, ← h2]
      exact h
    have hcancel : 3 ^ (p - i) = 3 ^ (q - i) + 1 :=
      Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ i) h3
    have hmodL : 3 ^ (p - i) % 3 = 0 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p - i ≠ 0)
      rw [hd, pow_succ]
      omega
    have hmodR : (3 ^ (q - i) + 1) % 3 = 1 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q - i ≠ 0)
      rw [hd, pow_succ]
      omega
    omega

/-- **Theorem A.3 (`thm:embed-solvable`, Neumann–Neumann 1959, Theorem 5.6)**:
every finite solvable group `G` of derived length `n` embeds into a two-generated finite solvable
group `H` of derived length at most `n + 2`. -/
theorem exists_embed_twoGen_solvable {G : Type} [Group G] [Finite G] [Group.IsSolvable G] :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (_ : Group.IsSolvable H)
      (φ : G →* H), Function.Injective φ ∧ IsTwoGenerated H ∧
        derivedLength H ≤ derivedLength G + 2 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  set m := Fintype.card G
  have hm_pos : 0 < m := Fintype.card_pos
  have _ : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  let e : Fin m ≃ G := (Fintype.equivFin G).symm
  -- First wreath product W₁ = (ZMod m → G) ⋊ C_m
  let W₁ := (ZMod m → G) ⋊[shiftAut (K := G) m] Multiplicative (ZMod m)
  have _ : Finite W₁ := Finite.of_equiv ((ZMod m → G) × Multiplicative (ZMod m))
    SemidirectProduct.equivProd.symm
  have _ : Group.IsSolvable (ZMod m → G) := isSolvable_pi_const
  have _ : Group.IsSolvable W₁ := isSolvable_semidirect_comm (shiftAut (K := G) m)
  have hdl_W₁ : derivedLength W₁ ≤ derivedLength G + 1 :=
    le_trans (derivedLength_semidirect_comm_le (shiftAut (K := G) m))
      (Nat.add_le_add_right derivedLength_pi_const_le 1)
  let c₁ : Multiplicative (ZMod m) := Multiplicative.ofAdd (1 : ZMod m)
  let hg : G → (ZMod m → G) := fun g j ↦ g ^ j.val
  have hcomm_W₁ : ∀ g : G,
      ⁅(SemidirectProduct.inl (hg g) : W₁), (SemidirectProduct.inr c₁ : W₁)⁆ =
        SemidirectProduct.inl (fun _ : ZMod m ↦ g) := by
    intro g
    have hstep : ⁅(SemidirectProduct.inl (hg g) : W₁), (SemidirectProduct.inr c₁ : W₁)⁆ =
        SemidirectProduct.inl (hg g * shiftAut (K := G) m c₁ (hg g)⁻¹) := by
      calc
        ⁅(SemidirectProduct.inl (hg g) : W₁), (SemidirectProduct.inr c₁ : W₁)⁆
            = SemidirectProduct.inl (hg g) *
                ((SemidirectProduct.inr c₁ : W₁) * SemidirectProduct.inl (hg g)⁻¹ *
                  (SemidirectProduct.inr c₁⁻¹ : W₁)) := by
              rw [commutatorElement_def, map_inv, map_inv]
              simp only [mul_assoc]
        _ = SemidirectProduct.inl (hg g) *
                SemidirectProduct.inl (shiftAut (K := G) m c₁ (hg g)⁻¹) := by
              rw [← SemidirectProduct.inl_aut]
        _ = SemidirectProduct.inl (hg g * shiftAut (K := G) m c₁ (hg g)⁻¹) :=
              (map_mul SemidirectProduct.inl _ _).symm
    rw [hstep]
    congr 1
    funext j
    change g ^ j.val * (g ^ (j - (1 : ZMod m)).val)⁻¹ = g
    by_cases hj : j = 0
    · subst hj
      have hneg1 : ((-1 : ZMod m)).val = m - 1 := by
        have h1 : ((-1 : ZMod m)).val = (m - 1) % m := by
          have : (-1 : ZMod m) = ((m - 1 : ℕ) : ZMod m) := by
            rw [Nat.cast_sub (by omega : 1 ≤ m), ZMod.natCast_self, Nat.cast_one, zero_sub]
          rw [this, ZMod.val_natCast]
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      simp only [zero_sub, ZMod.val_zero, pow_zero, one_mul, hneg1]
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      exact pow_card_eq_one
    · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h0 ↦ hj ((ZMod.val_eq_zero j).mp h0)
      have hj_lt : j.val < m := ZMod.val_lt j
      have hsub_val : (j - (1 : ZMod m)).val = j.val - 1 := by
        have h1 : j - (1 : ZMod m) = ((j.val - 1 : ℕ) : ZMod m) := by
          rw [Nat.cast_sub (by omega : 1 ≤ j.val), ZMod.natCast_zmod_val, Nat.cast_one]
        rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [hsub_val]
      have hpow : g ^ j.val = g * g ^ (j.val - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j.val)]
      rw [hpow, mul_inv_cancel_right]
  -- Second wreath product W₂ = (ZMod s → W₁) ⋊ C_s with s = 3^(m + 1)
  set s := 3 ^ (m + 1)
  have hs_pos : 0 < s := by positivity
  have _ : NeZero s := ⟨Nat.ne_of_gt hs_pos⟩
  let W₂ := (ZMod s → W₁) ⋊[shiftAut (K := W₁) s] Multiplicative (ZMod s)
  have _ : Finite W₂ := Finite.of_equiv ((ZMod s → W₁) × Multiplicative (ZMod s))
    SemidirectProduct.equivProd.symm
  have _ : Group.IsSolvable (ZMod s → W₁) := isSolvable_pi_const
  have _ : Group.IsSolvable W₂ := isSolvable_semidirect_comm (shiftAut (K := W₁) s)
  have hdl_W₂ : derivedLength W₂ ≤ derivedLength G + 2 := by
    have h1 : derivedLength W₂ ≤ derivedLength (ZMod s → W₁) + 1 :=
      derivedLength_semidirect_comm_le (shiftAut (K := W₁) s)
    have h2 : derivedLength (ZMod s → W₁) ≤ derivedLength W₁ :=
      derivedLength_pi_const_le (ι := ZMod s) (G := W₁)
    omega
  have hpow3_lt : ∀ i : Fin m, 3 ^ i.1 < 3 ^ m :=
    fun i ↦ Nat.pow_lt_pow_right (by omega : 1 < 3) i.2
  have hpow3_lt_s : ∀ i : Fin m, 3 ^ i.1 < s := fun i ↦ by
    have h1 := hpow3_lt i
    have h2 : 3 ^ m < s := Nat.pow_lt_pow_right (by omega : 1 < 3) (Nat.lt_succ_self m)
    omega
  have hpow3_val : ∀ i : Fin m, ((3 ^ i.1 : ℕ) : ZMod s).val = 3 ^ i.1 := fun i ↦ by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hpow3_lt_s i)]
  have hpow3_ne0 : ∀ i : Fin m, ((3 ^ i.1 : ℕ) : ZMod s) ≠ 0 := fun i h0 ↦ by
    have hval := congrArg ZMod.val h0
    rw [hpow3_val i, ZMod.val_zero] at hval
    have : 0 < 3 ^ i.1 := by positivity
    omega
  have hpow3_inj : Function.Injective (fun i : Fin m ↦ ((3 ^ i.1 : ℕ) : ZMod s)) := by
    intro i₁ i₂ h
    have hval := congrArg ZMod.val h
    rw [hpow3_val i₁, hpow3_val i₂] at hval
    exact Fin.ext ((Nat.pow_right_injective (by omega : 1 < 3)) hval)
  let f : ZMod s → W₁ := fun j ↦
    if j = 0 then SemidirectProduct.inr c₁
    else if h : ∃ i : Fin m, ((3 ^ i.1 : ℕ) : ZMod s) = j then
      SemidirectProduct.inl (hg (e (Classical.choose h)))
    else 1
  have hf_zero : f 0 = SemidirectProduct.inr c₁ := by simp [f]
  have hf_pow : ∀ i : Fin m, f ((3 ^ i.1 : ℕ) : ZMod s) = SemidirectProduct.inl (hg (e i)) := by
    intro i
    have hne := hpow3_ne0 i
    have hex : ∃ i' : Fin m, ((3 ^ i'.1 : ℕ) : ZMod s) = ((3 ^ i.1 : ℕ) : ZMod s) := ⟨i, rfl⟩
    have hch : Classical.choose hex = i := hpow3_inj (Classical.choose_spec hex)
    simp only [f, hne, ↓reduceIte, hex, ↓reduceDIte, hch]
  have hf_supp : ∀ j : ZMod s, f j ≠ 1 → j = 0 ∨ ∃ i : Fin m, ((3 ^ i.1 : ℕ) : ZMod s) = j := by
    intro j hj
    by_cases h0 : j = 0
    · exact Or.inl h0
    · by_cases hex : ∃ i : Fin m, ((3 ^ i.1 : ℕ) : ZMod s) = j
      · exact Or.inr hex
      · exfalso
        apply hj
        simp only [f, h0, ↓reduceIte, hex, ↓reduceDIte]
  let d₁ : Multiplicative (ZMod s) := Multiplicative.ofAdd (1 : ZMod s)
  let a : W₂ := SemidirectProduct.inr d₁
  let b : W₂ := SemidirectProduct.inl f
  let H : Subgroup W₂ := Subgroup.closure ({a, b} : Set W₂)
  have _ : Finite H := inferInstance
  have _ : Group.IsSolvable H := inferInstance
  have hdl_H : derivedLength H ≤ derivedLength G + 2 :=
    le_trans (derivedLength_le_of_injective H.subtype_injective) hdl_W₂
  have hH_twoGen : IsTwoGenerated H := by
    refine ⟨⟨a, Subgroup.subset_closure (Or.inl rfl)⟩,
      ⟨b, Subgroup.subset_closure (Or.inr rfl)⟩, ?_⟩
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hmem : x ∈ (Subgroup.closure
        ({⟨a, Subgroup.subset_closure (Or.inl rfl)⟩,
          ⟨b, Subgroup.subset_closure (Or.inr rfl)⟩} : Set H)).map H.subtype := by
      rw [MonoidHom.map_closure, Set.image_pair]
      exact hx
    obtain ⟨y, hy, hyx⟩ := hmem
    have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
    rwa [← hy_eq]
  -- Embed G into W₂ via delta at 0 : ZMod s of constant function on ZMod m
  let emb : G →* W₂ :=
    { toFun := fun g ↦
        SemidirectProduct.inl (fun j : ZMod s ↦
          if j = 0 then SemidirectProduct.inl (fun _ : ZMod m ↦ g) else 1)
      map_one' := by
        have hfun : (fun j : ZMod s ↦
            if j = 0 then (SemidirectProduct.inl (fun _ : ZMod m ↦ (1 : G)) : W₁) else 1) = 1 := by
          funext j
          split_ifs
          · exact map_one SemidirectProduct.inl
          · rfl
        rw [hfun, map_one]
      map_mul' := fun g₁ g₂ ↦ by
        rw [← map_mul]
        congr 1
        funext j
        by_cases hj : j = 0
        · subst hj
          simp only [↓reduceIte, Pi.mul_apply, ← map_mul]
          rfl
        · simp [hj] }
  have hemb_inj : Function.Injective emb := by
    intro g₁ g₂ h
    have h1 : (emb g₁).left 0 = (emb g₂).left 0 :=
      congrFun (congrArg SemidirectProduct.left h) 0
    change (if (0 : ZMod s) = 0 then (SemidirectProduct.inl (fun _ : ZMod m ↦ g₁) : W₁) else 1) =
      (if (0 : ZMod s) = 0 then (SemidirectProduct.inl (fun _ : ZMod m ↦ g₂) : W₁) else 1) at h1
    simp only [↓reduceIte] at h1
    exact congrFun (congrArg SemidirectProduct.left h1) (0 : ZMod m)
  have hemb_mem : ∀ g : G, emb g ∈ H := by
    intro g
    let i : Fin m := e.symm g
    let k : ℕ := 3 ^ i.1
    let di : Multiplicative (ZMod s) := d₁ ^ (-(k : ℤ))
    have hdi_toAdd : Multiplicative.toAdd di = -((k : ℕ) : ZMod s) := by
      simp [di, d₁]
    let bi : W₂ := a ^ (-(k : ℤ)) * b * a ^ (k : ℤ)
    have hbi_mem : bi ∈ H := by
      have haH : a ∈ H := Subgroup.subset_closure (Or.inl rfl)
      have hbH : b ∈ H := Subgroup.subset_closure (Or.inr rfl)
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.zpow_mem _ haH _) hbH)
        (Subgroup.zpow_mem _ haH _)
    have hbi_eq : bi = SemidirectProduct.inl (fun j : ZMod s ↦ f (j + ((k : ℕ) : ZMod s))) := by
      have ha_pow1 : a ^ (-(k : ℤ)) = SemidirectProduct.inr di := by
        simp only [a, di, map_zpow]
      have ha_pow2 : a ^ (k : ℤ) = SemidirectProduct.inr di⁻¹ := by
        simp only [a, di, zpow_neg, inv_inv, map_zpow]
      rw [show bi = a ^ (-(k : ℤ)) * b * a ^ (k : ℤ) from rfl, ha_pow1, ha_pow2]
      change SemidirectProduct.inr di * SemidirectProduct.inl f * SemidirectProduct.inr di⁻¹ = _
      rw [← SemidirectProduct.inl_aut]
      congr 1
      funext j
      change f (j - Multiplicative.toAdd di) = f (j + ((k : ℕ) : ZMod s))
      rw [hdi_toAdd, sub_neg_eq_add]
    have hcomm_H : ⁅bi, b⁆ ∈ H := by
      rw [commutatorElement_def]
      have hbH : b ∈ H := Subgroup.subset_closure (Or.inr rfl)
      exact H.mul_mem (H.mul_mem (H.mul_mem hbi_mem hbH) (H.inv_mem hbi_mem)) (H.inv_mem hbH)
    have hcomm_eq : ⁅bi, b⁆ = emb g := by
      rw [hbi_eq, show b = SemidirectProduct.inl f from rfl, inl_commutator]
      change SemidirectProduct.inl _ =
        SemidirectProduct.inl (fun j : ZMod s ↦
          if j = 0 then (SemidirectProduct.inl (fun _ : ZMod m ↦ g) : W₁) else 1)
      congr 1
      funext j
      change ⁅f (j + ((k : ℕ) : ZMod s)), f j⁆ =
        if j = 0 then SemidirectProduct.inl (fun _ : ZMod m ↦ g) else 1
      by_cases hj : j = 0
      · subst hj
        simp only [zero_add, ↓reduceIte, k, hf_pow i, hf_zero, i, Equiv.apply_symm_apply]
        exact hcomm_W₁ g
      · simp only [hj, ↓reduceIte]
        by_cases h1 : f j = 1
        · rw [h1, commutatorElement_def]
          simp
        · by_cases h2 : f (j + ((k : ℕ) : ZMod s)) = 1
          · rw [h2, commutatorElement_def]
            simp
          · exfalso
            have hj_supp := (hf_supp j h1).resolve_left hj
            obtain ⟨q, hq⟩ := hj_supp
            rcases hf_supp (j + ((k : ℕ) : ZMod s)) h2 with hsum0 | ⟨p, hp⟩
            · have hsum_val : (((3 ^ q.1 + 3 ^ i.1 : ℕ) : ZMod s)).val = 0 := by
                have heq0 : ((3 ^ q.1 + 3 ^ i.1 : ℕ) : ZMod s) = 0 := by
                  simpa only [Nat.cast_add, hq, k] using hsum0
                rw [heq0, ZMod.val_zero]
              have hlt : 3 ^ q.1 + 3 ^ i.1 < s := by
                have hq' := hpow3_lt q
                have hi' := hpow3_lt i
                have hs' : s = 3 * 3 ^ m := by dsimp only [s]; rw [pow_succ']
                omega
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hsum_val
              have hpos : 0 < 3 ^ q.1 + 3 ^ i.1 := by positivity
              exact hpos.ne' hsum_val
            · have heq_mod : ((3 ^ p.1 : ℕ) : ZMod s) = ((3 ^ q.1 + 3 ^ i.1 : ℕ) : ZMod s) := by
                simpa only [Nat.cast_add, hq, k] using hp
              have hlt_l : 3 ^ p.1 < s := hpow3_lt_s p
              have hlt_r : 3 ^ q.1 + 3 ^ i.1 < s := by
                have hq' := hpow3_lt q
                have hi' := hpow3_lt i
                have hs' : s = 3 * 3 ^ m := by dsimp only [s]; rw [pow_succ']
                omega
              have hval := congrArg ZMod.val heq_mod
              rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_l,
                Nat.mod_eq_of_lt hlt_r] at hval
              exact pow_three_add_ne_pow_three hval
    rwa [← hcomm_eq]
  let φ : G →* H := emb.codRestrict H hemb_mem
  have hφ_inj : Function.Injective φ := fun g₁ g₂ h ↦
    hemb_inj (congrArg Subtype.val h)
  exact ⟨H, inferInstance, inferInstance, inferInstance, φ, hφ_inj, hH_twoGen, hdl_H⟩

/-- **Lemma A.5 (`lem:solvable-reduce`)**: if `G` is solvable of derived length `n + 1`, then the
quotient `G ⧸ derivedSeries G n` is solvable of derived length `n`. -/
theorem derivedLength_quotient_derivedSeries {G : Type*} [Group G] [Group.IsSolvable G] {n : ℕ}
    (hlen : derivedLength G = n + 1) :
    derivedLength (G ⧸ Subgroup.derivedSeries G n) = n := by
  let N := Subgroup.derivedSeries G n
  have _ : N.Normal := Subgroup.derivedSeries_normal G n
  let π := QuotientGroup.mk' N
  have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective N
  rw [derivedLength_eq_iff]
  refine ⟨?_, ?_⟩
  · rw [← Subgroup.map_derivedSeries_eq hsurj n]
    rw [eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [Subgroup.mem_bot]
    exact (QuotientGroup.eq_one_iff x).mpr hx
  · intro k hk hbot
    rw [← Subgroup.map_derivedSeries_eq hsurj k] at hbot
    have hle_N : Subgroup.derivedSeries G k ≤ N := by
      intro x hx
      have h1 : π x ∈ (⊥ : Subgroup (G ⧸ N)) := hbot ▸ ⟨x, hx, rfl⟩
      rw [Subgroup.mem_bot] at h1
      exact (QuotientGroup.eq_one_iff x).mp h1
    have hcomm_bot : Subgroup.derivedSeries G (k + 1) = ⊥ := by
      rw [eq_bot_iff, Subgroup.derivedSeries_succ]
      calc
        ⁅Subgroup.derivedSeries G k, Subgroup.derivedSeries G k⁆
            ≤ ⁅N, N⁆ := Subgroup.commutator_mono hle_N hle_N
        _ = Subgroup.derivedSeries G (n + 1) := (Subgroup.derivedSeries_succ G n).symm
        _ = ⊥ := hlen ▸ derivedSeries_derivedLength G
    exact (derivedLength_eq_iff.mp hlen).2 (k + 1) (by omega) hcomm_bot

/-- **Lemma A.2 (`lem:two-gen-solvable`)**: for every `n ≥ 1`, there exists a two-generated finite
solvable group of derived length `n`. -/
theorem exists_twoGen_finite_solvable_derivedLength {n : ℕ} (hn : 1 ≤ n) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : Group.IsSolvable G),
      IsTwoGenerated G ∧ derivedLength G = n := by
  obtain ⟨G, _, _, _, hdl_G⟩ := exists_finite_solvable_derivedLength hn
  obtain ⟨H, _, _, _, φ, hφ_inj, hH_gen, hdl_H⟩ := exists_embed_twoGen_solvable (G := G)
  have hge : n ≤ derivedLength H := hdl_G ▸ derivedLength_le_of_injective hφ_inj
  have hle : derivedLength H ≤ n + 2 := hdl_G ▸ hdl_H
  have hcases : derivedLength H = n ∨ derivedLength H = n + 1 ∨ derivedLength H = n + 2 := by
    omega
  rcases hcases with h0 | h1 | h2
  · exact ⟨H, inferInstance, inferInstance, inferInstance, hH_gen, h0⟩
  · have _ : (Subgroup.derivedSeries H n).Normal := Subgroup.derivedSeries_normal H n
    exact ⟨H ⧸ Subgroup.derivedSeries H n, inferInstance, inferInstance, inferInstance,
      isTwoGenerated_of_surjective (QuotientGroup.mk'_surjective _) hH_gen,
      derivedLength_quotient_derivedSeries h1⟩
  · have _ : (Subgroup.derivedSeries H (n + 1)).Normal := Subgroup.derivedSeries_normal H (n + 1)
    let Q₁ := H ⧸ Subgroup.derivedSeries H (n + 1)
    have hQ₁_gen : IsTwoGenerated Q₁ :=
      isTwoGenerated_of_surjective (QuotientGroup.mk'_surjective _) hH_gen
    have hQ₁_len : derivedLength Q₁ = n + 1 := derivedLength_quotient_derivedSeries h2
    have _ : (Subgroup.derivedSeries Q₁ n).Normal := Subgroup.derivedSeries_normal Q₁ n
    exact ⟨Q₁ ⧸ Subgroup.derivedSeries Q₁ n, inferInstance, inferInstance, inferInstance,
      isTwoGenerated_of_surjective (QuotientGroup.mk'_surjective _) hQ₁_gen,
      derivedLength_quotient_derivedSeries hQ₁_len⟩

/-! ### 5. Lemma A.6 (`lem:WP-synt`), Proposition 2.13 (`prop:strict`), and
Corollary 5.2 (`cor:strict-nilp-solv`) -/

/-- **Lemma A.6 (`lem:WP-synt`, Holt–Rees–Röver Proposition 3.4.9)**: for a surjective morphism
`η : A* →* G` onto a group `G`, the syntactic monoid of the word problem `η⁻¹(1)` is isomorphic
to `G`. -/
theorem syntacticMonoid_wordProblem_mulEquiv {α : Type} {G : Type*} [Group G]
    (η : FreeMonoid α →* G) (hsurj : Function.Surjective η) :
    Nonempty (Language.SyntacticMonoid
      ((η ∘ FreeMonoid.ofList) ⁻¹' ({1} : Set G) : Language α) ≃* G) := by
  classical
  let L : Language α := (η ∘ FreeMonoid.ofList) ⁻¹' ({1} : Set G)
  change Nonempty (L.SyntacticMonoid ≃* G)
  have hiff : ∀ u v : FreeMonoid α,
      L.homSyntacticMonoid u = L.homSyntacticMonoid v ↔ η u = η v := by
    intro u v
    rw [Language.homSyntacticMonoid_iff_myhillCongruence]
    constructor
    · intro h
      obtain ⟨w, hw⟩ := hsurj (η u)⁻¹
      have hspec := h [] w.toList
      change η (FreeMonoid.ofList ([] ++ u.toList ++ w.toList)) = 1 ↔
        η (FreeMonoid.ofList ([] ++ v.toList ++ w.toList)) = 1 at hspec
      simp only [List.nil_append, FreeMonoid.ofList_append, map_mul] at hspec
      have h1 : η u * η w = 1 := by rw [hw, mul_inv_cancel]
      have h2 : η v * η w = 1 := hspec.mp h1
      rw [hw] at h2
      exact (eq_of_mul_inv_eq_one h2).symm
    · intro heq x y
      change η (FreeMonoid.ofList (x ++ u.toList ++ y)) = 1 ↔
        η (FreeMonoid.ofList (x ++ v.toList ++ y)) = 1
      simp only [FreeMonoid.ofList_append, map_mul]
      change η (FreeMonoid.ofList x) * η u * η (FreeMonoid.ofList y) = 1 ↔
        η (FreeMonoid.ofList x) * η v * η (FreeMonoid.ofList y) = 1
      rw [heq]
  let repL : L.SyntacticMonoid → FreeMonoid α :=
    fun m ↦ Classical.choose (homSyntacticMonoid_surjective L m)
  have hrepL : ∀ m : L.SyntacticMonoid, L.homSyntacticMonoid (repL m) = m :=
    fun m ↦ Classical.choose_spec (homSyntacticMonoid_surjective L m)
  let repG : G → FreeMonoid α := fun g ↦ Classical.choose (hsurj g)
  have hrepG : ∀ g : G, η (repG g) = g := fun g ↦ Classical.choose_spec (hsurj g)
  refine ⟨{
    toFun := fun m ↦ η (repL m)
    invFun := fun g ↦ L.homSyntacticMonoid (repG g)
    left_inv := fun m ↦ by
      dsimp only
      exact ((hiff _ _).mpr (hrepG (η (repL m)))).trans (hrepL m)
    right_inv := fun g ↦ by
      dsimp only
      have h1 : L.homSyntacticMonoid (repL (L.homSyntacticMonoid (repG g))) =
          L.homSyntacticMonoid (repG g) := hrepL _
      rw [(hiff _ _).mp h1, hrepG]
    map_mul' := fun m₁ m₂ ↦ by
      rw [← map_mul]
      refine (hiff _ _).mp ?_
      rw [hrepL, map_mul, hrepL, hrepL] }⟩

private theorem exists_surjective_hom_of_twoGen {α : Type} [Fintype α]
    (hcard : 2 ≤ Fintype.card α) {G : Type*} [Group G] [Finite G] (hgen : IsTwoGenerated G) :
    ∃ η : FreeMonoid α →* G, Function.Surjective η := by
  classical
  have hex_ne : ∃ a b : α, a ≠ b := by
    by_contra hall
    push Not at hall
    have _ : Subsingleton α := ⟨hall⟩
    have hle : Fintype.card α ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    omega
  obtain ⟨a, b, hab⟩ := hex_ne
  obtain ⟨g₁, g₂, hg⟩ := hgen
  let η : FreeMonoid α →* G := FreeMonoid.lift fun c ↦ if c = a then g₁ else if c = b then g₂ else 1
  refine ⟨η, ?_⟩
  let M : Submonoid G :=
    { carrier := Set.range η
      one_mem' := ⟨1, map_one η⟩
      mul_mem' := by rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨u * v, map_mul η u v⟩ }
  let S : Subgroup G := submonoidAsSubgroup M
  have hg₁ : g₁ ∈ S := ⟨FreeMonoid.of a, by simp [η]⟩
  have hg₂ : g₂ ∈ S := ⟨FreeMonoid.of b, by simp [η, hab.symm]⟩
  have htop : (⊤ : Subgroup G) ≤ S := by
    rw [← hg, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact hg₁
    · exact hg₂
  intro g
  exact htop (Subgroup.mem_top g)

/-- **Proposition 2.13 (`prop:strict`, nilpotent part)**: if `|A| ≥ 2` and `n ≥ 1`, then
`Gnil_A^{≤ n} ⊂ Gnil_A^{≤ n + 1}`. -/
theorem gnilLe_ssubset_succ {α : Type} [Fintype α] (hcard : 2 ≤ Fintype.card α)
    {n : ℕ} (hn : 1 ≤ n) :
    gnilLe α n ⊂ gnilLe α (n + 1) := by
  refine ⟨?_, ?_⟩
  · intro L hL
    rw [mem_gnilLe_iff] at hL ⊢
    obtain ⟨G, _, _, _, hcl, hrec⟩ := hL
    exact ⟨G, inferInstance, inferInstance, inferInstance, by omega, hrec⟩
  · intro hsub
    obtain ⟨G, _, _, _, hgen, hcl_G⟩ := exists_twoGen_finite_nilpotent_class (n := n + 1) (by omega)
    obtain ⟨η, hsurj⟩ := exists_surjective_hom_of_twoGen hcard hgen
    let L : Language α := (η ∘ FreeMonoid.ofList) ⁻¹' {1}
    have hL_in : L ∈ gnilLe α (n + 1) := by
      rw [mem_gnilLe_iff]
      exact ⟨G, inferInstance, inferInstance, inferInstance, le_of_eq hcl_G,
        recognizes_iff.mpr ⟨η, {1}, rfl⟩⟩
    have hL_prev : L ∈ gnilLe α n := hsub hL_in
    rw [mem_gnilLe_iff] at hL_prev
    obtain ⟨H, _, _, _, hcl_H, hrec_H⟩ := hL_prev
    have hdiv : Divides L.SyntacticMonoid H := recognizes_iff_syntacticMonoid_divides.mp hrec_H
    obtain ⟨e⟩ := syntacticMonoid_wordProblem_mulEquiv η hsurj
    obtain ⟨N, φ, hφ_surj⟩ := divides_iff.mp hdiv
    let S : Subgroup H := submonoidAsSubgroup N
    let toN : S →* N :=
      { toFun := fun s ↦ ⟨s.1, s.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    let ψ : S →* G := e.toMonoidHom.comp (φ.comp toN)
    have hψ_surj : Function.Surjective ψ := by
      intro g
      obtain ⟨s, hs⟩ := hφ_surj (e.symm g)
      exact ⟨⟨s.1, s.2⟩, by simp [ψ, toN, hs]⟩
    have hcl_le : Group.nilpotencyClass G ≤ n := by
      calc
        Group.nilpotencyClass G ≤ Group.nilpotencyClass S :=
          Group.nilpotencyClass_le_of_surjective ψ hψ_surj
        _ ≤ Group.nilpotencyClass H := Subgroup.nilpotencyClass_le S
        _ ≤ n := hcl_H
    omega

/-- **Proposition 2.13 (`prop:strict`, solvable part)**: if `|A| ≥ 2` and `n ≥ 1`, then
`Gsol_A^{≤ n} ⊂ Gsol_A^{≤ n + 1}`. -/
theorem gsolLe_ssubset_succ {α : Type} [Fintype α] (hcard : 2 ≤ Fintype.card α)
    {n : ℕ} (hn : 1 ≤ n) :
    gsolLe α n ⊂ gsolLe α (n + 1) := by
  refine ⟨?_, ?_⟩
  · intro L hL
    rw [mem_gsolLe_iff] at hL ⊢
    obtain ⟨G, _, _, _, hdl, hrec⟩ := hL
    exact ⟨G, inferInstance, inferInstance, inferInstance, by omega, hrec⟩
  · intro hsub
    obtain ⟨G, _, _, _, hgen, hdl_G⟩ :=
      exists_twoGen_finite_solvable_derivedLength (n := n + 1) (by omega)
    obtain ⟨η, hsurj⟩ := exists_surjective_hom_of_twoGen hcard hgen
    let L : Language α := (η ∘ FreeMonoid.ofList) ⁻¹' {1}
    have hL_in : L ∈ gsolLe α (n + 1) := by
      rw [mem_gsolLe_iff]
      exact ⟨G, inferInstance, inferInstance, inferInstance, le_of_eq hdl_G,
        recognizes_iff.mpr ⟨η, {1}, rfl⟩⟩
    have hL_prev : L ∈ gsolLe α n := hsub hL_in
    rw [mem_gsolLe_iff] at hL_prev
    obtain ⟨H, _, _, _, hdl_H, hrec_H⟩ := hL_prev
    have hdiv : Divides L.SyntacticMonoid H := recognizes_iff_syntacticMonoid_divides.mp hrec_H
    obtain ⟨e⟩ := syntacticMonoid_wordProblem_mulEquiv η hsurj
    obtain ⟨N, φ, hφ_surj⟩ := divides_iff.mp hdiv
    let S : Subgroup H := submonoidAsSubgroup N
    let toN : S →* N :=
      { toFun := fun s ↦ ⟨s.1, s.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    let ψ : S →* G := e.toMonoidHom.comp (φ.comp toN)
    have hψ_surj : Function.Surjective ψ := by
      intro g
      obtain ⟨s, hs⟩ := hφ_surj (e.symm g)
      exact ⟨⟨s.1, s.2⟩, by simp [ψ, toN, hs]⟩
    have hdl_le : derivedLength G ≤ n := by
      calc
        derivedLength G ≤ derivedLength S := derivedLength_le_of_surjective hψ_surj
        _ ≤ derivedLength H := derivedLength_le_of_injective S.subtype_injective
        _ ≤ n := hdl_H
    omega

/-- **Corollary 5.2 (`cor:strict-nilp-solv`, nilpotent hierarchy)**: for `|A| ≥ 2` and `n ≥ 1`,
`RExt(Gnil_A^{≤ n}) ⊂ RExt(Gnil_A^{≤ n + 1}) ⊂ RExt(G_A)`. -/
theorem rext_gnilLe_strict_hierarchy {α : Type} [Fintype α] [Nonempty α]
    (hcard : 2 ≤ Fintype.card α) {n : ℕ} (hn : 1 ≤ n) :
    rext (gnilLe α n) ⊂ rext (gnilLe α (n + 1)) ∧
      rext (gnilLe α (n + 1)) ⊂ rext (groupLang α) := by
  have h1 : gnilLe α n ⊂ gnilLe α (n + 1) := gnilLe_ssubset_succ hcard hn
  have h2 : gnilLe α (n + 1) ⊂ gnilLe α (n + 2) := gnilLe_ssubset_succ hcard (by omega)
  have h2_grp : gnilLe α (n + 1) ⊂ groupLang α :=
    ⟨gnilLe_subset_groupLang α (n + 1), fun hsub ↦
      h2.2 ((gnilLe_subset_groupLang α (n + 2)).trans hsub)⟩
  exact ⟨rext_ssubset_of_ssubset_groupLang (gnilLe_isLocalVariety α n)
      (gnilLe_isLocalVariety α (n + 1)) h1 (gnilLe_subset_groupLang α (n + 1)),
    rext_ssubset_of_ssubset_groupLang (gnilLe_isLocalVariety α (n + 1))
      (groupLang_isLocalVariety α) h2_grp subset_rfl⟩

/-- **Corollary 5.2 (`cor:strict-nilp-solv`, solvable hierarchy)**: for `|A| ≥ 2` and `n ≥ 1`,
`RExt(Gsol_A^{≤ n}) ⊂ RExt(Gsol_A^{≤ n + 1}) ⊂ RExt(G_A)`. -/
theorem rext_gsolLe_strict_hierarchy {α : Type} [Fintype α] [Nonempty α]
    (hcard : 2 ≤ Fintype.card α) {n : ℕ} (hn : 1 ≤ n) :
    rext (gsolLe α n) ⊂ rext (gsolLe α (n + 1)) ∧
      rext (gsolLe α (n + 1)) ⊂ rext (groupLang α) := by
  have h1 : gsolLe α n ⊂ gsolLe α (n + 1) := gsolLe_ssubset_succ hcard hn
  have h2 : gsolLe α (n + 1) ⊂ gsolLe α (n + 2) := gsolLe_ssubset_succ hcard (by omega)
  have h2_grp : gsolLe α (n + 1) ⊂ groupLang α :=
    ⟨gsolLe_subset_groupLang α (n + 1), fun hsub ↦
      h2.2 ((gsolLe_subset_groupLang α (n + 2)).trans hsub)⟩
  exact ⟨rext_ssubset_of_ssubset_groupLang (gsolLe_isLocalVariety α n)
      (gsolLe_isLocalVariety α (n + 1)) h1 (gsolLe_subset_groupLang α (n + 1)),
    rext_ssubset_of_ssubset_groupLang (gsolLe_isLocalVariety α (n + 1))
      (groupLang_isLocalVariety α) h2_grp subset_rfl⟩

end Papers.arxiv_2506_14134
