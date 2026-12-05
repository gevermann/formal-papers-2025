module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean F. Du Plessis, Zurab Janelidze,
   Bernardus A. Wessels, "What is Connectivity?", arXiv:2501.19226,
   https://arxiv.org/abs/2501.19226, DOI: https://doi.org/10.1007/s10485-025-09840-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.BooleanAlgebra.Atomic
public import PaperLib.Order.CompleteLattice.Divisibility
public import Mathlib.Order.Atoms
public import Mathlib.Order.CompleteBooleanAlgebra
public import Papers.arxiv_2501_19226.AbsoluteConnectivity

/-!
# Divisibility, Atomic Boolean Algebras, and Non-Frame Absolute Connectivity Lattices

Typical connectivity of elements satisfying `(E1)`, the natural-number divisibility lattice
`Nat.DvdOrder` as a non-separated Serra connectivity lattice, totally mail-disconnected chainmails
and complete atomic Boolean algebras, the atomistic characterization of Boolean absolute
connectivity lattices, the 11-element non-distributive exterior `Exterior SevenElemChainmail`, and
adjoined-bottom absolute connectivity lattices `WithBot L`, formalizing Section 4 (lines 905–977
and 995–996) of *What is connectivity?* by Jean F. Du Plessis, Zurab Janelidze, and Bernardus A.
Wessels (`arXiv:2501.19226`) inside `namespace Papers.arxiv_2501_19226` under standard Lean
axioms.

## Main declarations

- **Typical connectivity of `(E1)` elements:**
  `setOf_isCondE1_not_isCl0`, `setOf_isCondE1_isCl1`, `isTypicalConnectivity_setOf_isCondE1`,
  `isConnectivity_setOf_isCondE1`.
- **Natural-number divisibility lattice (`Nat.DvdOrder`):**
  `dvdOrder_top_eq_ofNat_zero`, `dvdOrder_bot_eq_ofNat_one`,
  `dvdOrder_isTotallyMailDisconnectedIn_ne_bot_iff`, `dvdOrder_isCondE1_iff_supPrime`,
  `dvdOrder_isCondE1_iff_eq_top_or_prime_pow`, `dvdOrder_isCl2_setOf_isCondE1`,
  `dvdOrder_isSerraConnectivity_setOf_isCondE1`, `dvdOrder_connComponents_top`,
  `dvdOrder_not_isCl3_setOf_isCondE1`, `dvdOrder_not_isSeparatedConnectivity_setOf_isCondE1`.
- **Totally mail-disconnected chainmails and complete atomic Boolean algebras:**
  `isTotallyMailDisconnected_univ_iff_forall_le_imp_eq`,
  `eq_singleton_of_isMail_of_isTotallyMailDisconnected_univ`,
  `isChainmail_of_isTotallyMailDisconnected_univ`,
  `exteriorOrderIsoSetOfTotallyMailDisconnected`,
  `caba_isAbsolutelyConnected_iff_isAtom`, `caba_absolutelyConnectedSet`,
  `caba_isAbsoluteConnectivity`, `caba_isTotallyMailDisconnected_absolutelyConnectedSet`,
  `orderIsoSetOfIsAbsoluteConnectivityOfTotallyMailDisconnected`,
  `completeAtomicBooleanAlgebraOfOrderIso`,
  `completeAtomicBooleanAlgebraOfIsAbsoluteConnectivityOfTotallyMailDisconnected`.
- **Atoms, atomistic complete lattices, and `Fin 3` comparison:**
  `IsCl1Half.isAbsolutelyConnected_of_isAtom`,
  `isAtom_of_isAbsolutelyConnected_of_isAtomistic`,
  `isAtomistic_absoluteConnectivity_tfae`,
  `isAtomistic_of_isAtomic_of_booleanAlgebra`,
  `fin_three_absolutelyConnectedSet`, `fin_three_isAbsoluteConnectivity`,
  `fin_three_isAtomic_and_isAbsoluteConnectivity_not_atoms_not_booleanAlgebra`.
- **Eleven-element non-distributive exterior `Exterior SevenElemChainmail`:**
  `exterior_sevenElemChainmail_coe_iff`,
  `exterior_sevenElemChainmail_isAbsoluteConnectivity`,
  `exterior_sevenElemChainmail_e2_sup_e3`, `exterior_sevenElemChainmail_e4_inf_sup`,
  `exterior_sevenElemChainmail_inf_sup_inf`, `exterior_sevenElemChainmail_not_distrib`,
  `isEmpty_frame_exterior_sevenElemChainmail`.
- **Adjoining a new bottom element (`WithBot L`):**
  `instCompleteLatticeWithBot`, `withBot_isTotallyMailDisconnectedIn_ne_bot_iff`,
  `absolutelyConnectedSet_withBot`, `isAbsoluteConnectivity_withBot`,
  `withBotOrderIsoExterior`, `withBot_frame_iff`,
  `isEmpty_frame_withBot_diamondM3`, `withBot_diamondM3_isAbsoluteConnectivity_and_not_frame`.

## Source correspondence

From `main.tex` (`arXiv:2501.19226`, Section 4):
- Unlabeled `(E1)` typical-connectivity observation (line 905): `setOf_isCondE1_not_isCl0`,
  `setOf_isCondE1_isCl1`, `isTypicalConnectivity_setOf_isCondE1`.
- Example `\label{exaT}` (lines 907–909): `dvdOrder_top_eq_ofNat_zero`,
  `dvdOrder_bot_eq_ofNat_one`, `dvdOrder_isTotallyMailDisconnectedIn_ne_bot_iff`,
  `dvdOrder_isCondE1_iff_supPrime`, `dvdOrder_isCondE1_iff_eq_top_or_prime_pow`,
  `dvdOrder_isSerraConnectivity_setOf_isCondE1`,
  `dvdOrder_not_isSeparatedConnectivity_setOf_isCondE1`.
- Example `\label{exaU}` (lines 911–913): `isChainmail_of_isTotallyMailDisconnected_univ`,
  `exteriorOrderIsoSetOfTotallyMailDisconnected`, `caba_isAbsolutelyConnected_iff_isAtom`,
  `caba_absolutelyConnectedSet`, `caba_isAbsoluteConnectivity`,
  `caba_isTotallyMailDisconnected_absolutelyConnectedSet`,
  `orderIsoSetOfIsAbsoluteConnectivityOfTotallyMailDisconnected`,
  `completeAtomicBooleanAlgebraOfIsAbsoluteConnectivityOfTotallyMailDisconnected`.
- Atom remarks and Theorem `\label{thmX}` (lines 915–926):
  `IsCl1Half.isAbsolutelyConnected_of_isAtom`,
  `isAtom_of_isAbsolutelyConnected_of_isAtomistic`,
  `isAtomistic_absoluteConnectivity_tfae`, `isAtomistic_of_isAtomic_of_booleanAlgebra`,
  `fin_three_isAtomic_and_isAbsoluteConnectivity_not_atoms_not_booleanAlgebra`.
- Example `\label{exaAA}` and Figure `\label{figB}` (lines 930–977):
  `exterior_sevenElemChainmail_coe_iff`, `exterior_sevenElemChainmail_isAbsoluteConnectivity`,
  `exterior_sevenElemChainmail_e2_sup_e3`, `exterior_sevenElemChainmail_e4_inf_sup`,
  `exterior_sevenElemChainmail_inf_sup_inf`, `exterior_sevenElemChainmail_not_distrib`,
  `isEmpty_frame_exterior_sevenElemChainmail`.
- Example `\label{exaAB}` (lines 995–996): `instCompleteLatticeWithBot`,
  `withBot_isTotallyMailDisconnectedIn_ne_bot_iff`, `absolutelyConnectedSet_withBot`,
  `isAbsoluteConnectivity_withBot`, `withBotOrderIsoExterior`, `withBot_frame_iff`,
  `withBot_diamondM3_isAbsoluteConnectivity_and_not_frame`.

## Formalization Notes

- **`arXiv:2501.19226`, `main.tex`, Theorem `\label{thmX}`, line 917 (terminology note on
  "atomic complete lattice"):** Line 915 introduces lattices in which "every element is a join of
  atoms" (`IsAtomistic`), and Theorem `\label{thmX}` on line 917 states that for an "atomic
  complete lattice" $L$, `(i)` $L$ is an absolute connectivity lattice, `(ii)` absolutely
  connected elements coincide with atoms, and `(iii)` $L$ is a Boolean algebra are equivalent. In
  order theory, "atomic" is also used in the weaker sense that every non-bottom element lies above
  an atom (`IsAtomic`). Under `IsAtomistic L`, all conditions `(i)`–`(iii)` (and complete atomic
  Boolean algebra structure) are equivalent (`isAtomistic_absoluteConnectivity_tfae`), and under
  `IsAtomic L` condition `(iii)` still implies `IsAtomistic L` and hence `(i)` and `(ii)`
  (`isAtomistic_of_isAtomic_of_booleanAlgebra`). However, if "atomic" is read in the weaker sense
  `IsAtomic L`, then the 3-element chain `Fin 3` satisfies `IsAtomic (Fin 3)` and `(i)`, whereas
  `(ii)` and `(iii)` fail because `2 : Fin 3` is absolutely connected without being an atom and
  `Fin 3` admits no Boolean algebra structure
  (`fin_three_isAtomic_and_isAbsoluteConnectivity_not_atoms_not_booleanAlgebra`).
-/

@[expose] public section

namespace Papers.arxiv_2501_19226

open scoped Papers.arxiv_2501_19226

/-! ### 1. Typical Connectivity of Elements Satisfying `(E1)` -/

section CondE1TypicalConnectivity

/-- Condition `(CL0)` never holds for the subset `{a : L | IsCondE1 a}` of a complete lattice. -/
theorem setOf_isCondE1_not_isCl0 (L : Type*) [CompleteLattice L] :
    ¬ IsCl0 {a : L | IsCondE1 a} := by
  rw [isCl0_iff]
  exact not_isCondE1_bot

/-- The subset `{a : L | IsCondE1 a}` satisfies `(CL1)` in every complete lattice `L`. -/
theorem setOf_isCondE1_isCl1 (L : Type*) [CompleteLattice L] :
    IsCl1 {a : L | IsCondE1 a} := by
  rw [isCl1_iff]
  intro X hXC ⟨x₀, hx₀⟩ ⟨b, hb_ne, hbX⟩
  refine isCondE1_iff.mpr ⟨?_, fun x y hle hinf ↦ ?_⟩
  · intro hbot
    exact hb_ne (le_bot_iff.mp ((hbX x₀ hx₀).trans ((le_sSup hx₀).trans hbot.le)))
  · have hx₀_e1 : IsCondE1 x₀ := hXC hx₀
    rcases (isCondE1_iff.mp hx₀_e1).2 ((le_sSup hx₀).trans hle) hinf with hx₀x | hx₀y
    · refine Or.inl (sSup_le fun c hcX ↦ ?_)
      rcases (isCondE1_iff.mp (hXC hcX)).2 ((le_sSup hcX).trans hle) hinf with hcx | hcy
      · exact hcx
      · exact False.elim (hb_ne (le_bot_iff.mp
          ((le_inf ((hbX x₀ hx₀).trans hx₀x) ((hbX c hcX).trans hcy)).trans hinf.le)))
    · refine Or.inr (sSup_le fun c hcX ↦ ?_)
      rcases (isCondE1_iff.mp (hXC hcX)).2 ((le_sSup hcX).trans hle) hinf with hcx | hcy
      · exact False.elim (hb_ne (le_bot_iff.mp
          ((le_inf ((hbX c hcX).trans hcx) ((hbX x₀ hx₀).trans hx₀y)).trans hinf.le)))
      · exact hcy

/-- For every complete lattice `L`, `(L, {a : L | IsCondE1 a})` is a typical connectivity
lattice. -/
theorem isTypicalConnectivity_setOf_isCondE1 (L : Type*) [CompleteLattice L] :
    IsTypicalConnectivity {a : L | IsCondE1 a} :=
  isTypicalConnectivity_iff.mpr ⟨setOf_isCondE1_isCl1 L, setOf_isCondE1_not_isCl0 L⟩

/-- For every complete lattice `L`, `{a : L | IsCondE1 a}` is a connectivity in `L`. -/
theorem isConnectivity_setOf_isCondE1 (L : Type*) [CompleteLattice L] :
    IsConnectivity {a : L | IsCondE1 a} :=
  (isTypicalConnectivity_setOf_isCondE1 L).isConnectivity

end CondE1TypicalConnectivity

/-! ### 2. The Divisibility Complete Lattice `Nat.DvdOrder` -/

section DivisibilityConnectivity

/-- In `Nat.DvdOrder`, `0` wrapped as `Nat.DvdOrder.ofNat 0` is the top element `⊤`. -/
theorem dvdOrder_top_eq_ofNat_zero : (⊤ : Nat.DvdOrder) = Nat.DvdOrder.ofNat 0 := rfl

/-- In `Nat.DvdOrder`, `1` wrapped as `Nat.DvdOrder.ofNat 1` is the bottom element `⊥`. -/
theorem dvdOrder_bot_eq_ofNat_one : (⊥ : Nat.DvdOrder) = Nat.DvdOrder.ofNat 1 := rfl

/-- A subset `S` of `Nat.DvdOrder` is totally mail-disconnected in `{x | x ≠ ⊥}` if and only if
`S` does not contain `1` (`⊥`) and distinct elements of `S` have coprime natural values. -/
theorem dvdOrder_isTotallyMailDisconnectedIn_ne_bot_iff {S : Set Nat.DvdOrder} :
    IsTotallyMailDisconnectedIn {x : Nat.DvdOrder | x ≠ ⊥} S ↔
      Nat.DvdOrder.ofNat 1 ∉ S ∧ S.Pairwise (fun x y ↦ Nat.Coprime x.val y.val) := by
  rw [isTotallyMailDisconnectedIn_ne_bot_iff]
  refine and_congr ?_ ⟨fun h _ hx _ hy hne ↦ Nat.DvdOrder.disjoint_iff_coprime.mp (h hx hy hne),
    fun h _ hx _ hy hne ↦ Nat.DvdOrder.disjoint_iff_coprime.mpr (h hx hy hne)⟩
  exact ⟨fun h h1 ↦ h (Nat.DvdOrder.ofNat 1) h1 rfl,
    fun h x hx hxbot ↦ h (by rwa [hxbot] at hx)⟩

/-- In `Nat.DvdOrder`, condition `(E1)` coincides with binary join-primality (`SupPrime`). -/
theorem dvdOrder_isCondE1_iff_supPrime {a : Nat.DvdOrder} :
    IsCondE1 a ↔ SupPrime a := by
  rw [isCondE1_iff, Nat.DvdOrder.supPrime_iff_disjoint]
  exact and_congr Iff.rfl (forall₂_congr fun _ _ ↦
    forall_congr' fun _ ↦ imp_congr_left disjoint_iff.symm)

/-- An element `a : Nat.DvdOrder` satisfies `(E1)` if and only if `a` is `0` (`⊤`) or a prime
power `p ^ k` with `Nat.Prime p` and `1 ≤ k`. -/
theorem dvdOrder_isCondE1_iff_eq_top_or_prime_pow {a : Nat.DvdOrder} :
    IsCondE1 a ↔
      a = Nat.DvdOrder.ofNat 0 ∨
        ∃ p k : ℕ, Nat.Prime p ∧ 1 ≤ k ∧ a = Nat.DvdOrder.ofNat (p ^ k) := by
  rw [dvdOrder_isCondE1_iff_supPrime, Nat.DvdOrder.supPrime_iff_eq_top_or_prime_pow,
    Nat.DvdOrder.ofNat_zero]
  exact or_congr Iff.rfl (exists_congr fun _ ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ Nat.DvdOrder.ext_iff.symm)

/-- Every element of `Nat.DvdOrder` is a supremum of elements satisfying `(E1)`. -/
theorem dvdOrder_isCl2_setOf_isCondE1 : IsCl2 {a : Nat.DvdOrder | IsCondE1 a} :=
  isCl2_iff.mpr fun x ↦
    let ⟨S, hS, hx⟩ := Nat.DvdOrder.exists_subset_supPrime_sSup_eq x
    ⟨S, fun s hs ↦ dvdOrder_isCondE1_iff_supPrime.mpr (hS s hs), hx⟩

/-- `(Nat.DvdOrder, {a | IsCondE1 a})` is a Serra connectivity lattice. -/
theorem dvdOrder_isSerraConnectivity_setOf_isCondE1 :
    IsSerraConnectivity {a : Nat.DvdOrder | IsCondE1 a} :=
  isSerraConnectivity_iff.mpr
    ⟨isTypicalConnectivity_setOf_isCondE1 Nat.DvdOrder, dvdOrder_isCl2_setOf_isCondE1⟩

/-- In `(Nat.DvdOrder, {a | IsCondE1 a})`, the unique component of `⊤` (`0`) is `⊤` itself. -/
theorem dvdOrder_connComponents_top :
    connComponents {a : Nat.DvdOrder | IsCondE1 a} ⊤ = {⊤} :=
  connComponents_of_mem (dvdOrder_isCondE1_iff_eq_top_or_prime_pow.mpr (Or.inl rfl))

/-- `(Nat.DvdOrder, {a | IsCondE1 a})` fails `(CL3)`: all primes form a totally mail-disconnected
subset of `{a | IsCondE1 a}` with join `⊤`, yet `connComponents {a | IsCondE1 a} ⊤ = {⊤}`. -/
theorem dvdOrder_not_isCl3_setOf_isCondE1 :
    ¬ IsCl3 {a : Nat.DvdOrder | IsCondE1 a} := by
  intro hcl3
  let P : Set Nat.DvdOrder := {x : Nat.DvdOrder | Nat.Prime x.val}
  have hP_sub : P ⊆ {a : Nat.DvdOrder | IsCondE1 a} := fun x hx ↦
    dvdOrder_isCondE1_iff_eq_top_or_prime_pow.mpr
      (Or.inr ⟨x.val, 1, hx, le_rfl, Nat.DvdOrder.ext (pow_one x.val).symm⟩)
  have hP_ne_bot : IsTotallyMailDisconnectedIn {x : Nat.DvdOrder | x ≠ ⊥} P :=
    dvdOrder_isTotallyMailDisconnectedIn_ne_bot_iff.mpr
      ⟨Nat.not_prime_one, fun _ hx _ hy hne ↦
        (Nat.coprime_primes hx hy).mpr fun hval ↦ hne (Nat.DvdOrder.ext hval)⟩
  have hP_dis : IsTotallyMailDisconnectedIn {a : Nat.DvdOrder | IsCondE1 a} P :=
    isTotallyMailDisconnectedIn_iff.mpr ⟨hP_sub, fun _ hx _ hy ⟨q, hqC, hqx, hqy⟩ ↦
      (isTotallyMailDisconnectedIn_iff.mp hP_ne_bot).2 hx hy ⟨q, hqC.ne_bot, hqx, hqy⟩⟩
  let D : Exterior ↥{a : Nat.DvdOrder | IsCondE1 a} := Exterior.ofTotallyMailDisconnectedIn hP_dis
  have hjoin : connAdjLeft {a : Nat.DvdOrder | IsCondE1 a} D = ⊤ := by
    rw [connAdjLeft_def, Exterior.toAmbientSet_ofTotallyMailDisconnectedIn]
    exact Nat.DvdOrder.sSup_primes_eq_top
  have hcomp := isCl3_iff.mp hcl3 D
  rw [Exterior.toAmbientSet_ofTotallyMailDisconnectedIn, hjoin,
    dvdOrder_connComponents_top] at hcomp
  have hmem : (⊤ : Nat.DvdOrder) ∈ P := by rw [hcomp]; exact Set.mem_singleton ⊤
  exact Nat.not_prime_zero hmem

/-- `(Nat.DvdOrder, {a | IsCondE1 a})` is not a separated connectivity lattice. -/
theorem dvdOrder_not_isSeparatedConnectivity_setOf_isCondE1 :
    ¬ IsSeparatedConnectivity {a : Nat.DvdOrder | IsCondE1 a} :=
  fun hsep ↦ dvdOrder_not_isCl3_setOf_isCondE1 (isSeparatedConnectivity_iff.mp hsep).2

end DivisibilityConnectivity

/-! ### 3. Totally Mail-Disconnected Chainmails and Complete Atomic Boolean Algebras -/

section TotallyDisconnectedAndCABA

/-- A poset `Γ` has `Set.univ` totally mail-disconnected if and only if its partial order is
discrete (`x ≤ y → x = y`). -/
theorem isTotallyMailDisconnected_univ_iff_forall_le_imp_eq {Γ : Type*} [PartialOrder Γ] :
    IsTotallyMailDisconnected (Set.univ : Set Γ) ↔ ∀ x y : Γ, x ≤ y → x = y := by
  rw [isTotallyMailDisconnected_iff]
  exact ⟨fun h x y hxy ↦ h trivial trivial ⟨x, le_rfl, hxy⟩,
    fun h x _ y _ ⟨q, hqx, hqy⟩ ↦ (h q x hqx).symm.trans (h q y hqy)⟩

/-- In a poset `Γ` with `IsTotallyMailDisconnected (Set.univ : Set Γ)`, every mail is a
singleton. -/
theorem eq_singleton_of_isMail_of_isTotallyMailDisconnected_univ {Γ : Type*} [PartialOrder Γ]
    (h : IsTotallyMailDisconnected (Set.univ : Set Γ)) {M : Set Γ} (hM : IsMail M) :
    ∃ x : Γ, M = {x} := by
  obtain ⟨⟨x, hx⟩, b, hb⟩ := isMail_iff.mp hM
  exact ⟨x, Set.Subset.antisymm
    (fun y hy ↦ Set.mem_singleton_iff.mpr (h trivial trivial ⟨b, hb y hy, hb x hx⟩))
    (Set.singleton_subset_iff.mpr hx)⟩

/-- Every poset `Γ` with `IsTotallyMailDisconnected (Set.univ : Set Γ)` is a chainmail, since all
mails in `Γ` are singletons. -/
theorem isChainmail_of_isTotallyMailDisconnected_univ {Γ : Type*} [PartialOrder Γ]
    (h : IsTotallyMailDisconnected (Set.univ : Set Γ)) : IsChainmail Γ :=
  isChainmail_iff_forall_isMail_exists_isLUB.mpr fun _ hM ↦
    let ⟨x, hx⟩ := eq_singleton_of_isMail_of_isTotallyMailDisconnected_univ h hM
    hx ▸ ⟨x, isLUB_singleton⟩

/-- When `Γ` is totally mail-disconnected, `Exterior Γ` is order-isomorphic to the powerset
lattice `Set Γ` via underlying-set coercion. -/
def exteriorOrderIsoSetOfTotallyMailDisconnected {Γ : Type*} [PartialOrder Γ]
    (h : IsTotallyMailDisconnected (Set.univ : Set Γ)) : Exterior Γ ≃o Set Γ where
  toFun D := (D : Set Γ)
  invFun S := ⟨S, h.mono (Set.subset_univ S)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {D₁ D₂} := by
    change (D₁ : Set Γ) ⊆ (D₂ : Set Γ) ↔ D₁ ≤ D₂
    rw [Exterior.le_iff]
    refine ⟨fun hsub x hx ↦ ⟨x, hsub hx, le_rfl⟩, fun hle x hx ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := hle x hx
    exact (isTotallyMailDisconnected_univ_iff_forall_le_imp_eq.mp h x y hxy) ▸ hy

/-- Evaluation of `exteriorOrderIsoSetOfTotallyMailDisconnected` returns the underlying set. -/
@[simp]
lemma exteriorOrderIsoSetOfTotallyMailDisconnected_apply {Γ : Type*} [PartialOrder Γ]
    (h : IsTotallyMailDisconnected (Set.univ : Set Γ)) (D : Exterior Γ) :
    exteriorOrderIsoSetOfTotallyMailDisconnected h D = (D : Set Γ) := rfl

/-- Evaluation of `(exteriorOrderIsoSetOfTotallyMailDisconnected h).symm` wraps `S : Set Γ`. -/
@[simp]
lemma coe_exteriorOrderIsoSetOfTotallyMailDisconnected_symm_apply {Γ : Type*} [PartialOrder Γ]
    (h : IsTotallyMailDisconnected (Set.univ : Set Γ)) (S : Set Γ) :
    (((exteriorOrderIsoSetOfTotallyMailDisconnected h).symm S : Exterior Γ) : Set Γ) = S := rfl

private lemma booleanAlgebra_compat {L : Type*} [CompleteLattice L]
    (hB : { B : BooleanAlgebra L // B.toDistribLattice.toLattice = CompleteLattice.toLattice }) :
    (∀ x y z : L, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) ∧
      ∀ a : L, ∃ c : L, a ⊔ c = ⊤ ∧ a ⊓ c = ⊥ := by
  have hsup : ∀ x y : L, hB.1.sup x y = x ⊔ y := fun x y ↦
    congrFun (congrFun (congrArg (fun i : Lattice L ↦ i.toSemilatticeSup.sup) hB.2) x) y
  have hinf : ∀ x y : L, hB.1.inf x y = x ⊓ y := fun x y ↦
    congrFun (congrFun (congrArg (fun i : Lattice L ↦ i.toSemilatticeInf.inf) hB.2) x) y
  have hle : ∀ x y : L, hB.1.le x y ↔ x ≤ y := fun x y ↦
    of_eq (congrFun (congrFun (congrArg
      (fun i : Lattice L ↦ i.toSemilatticeSup.toPartialOrder.le) hB.2) x) y)
  refine ⟨fun x y z ↦ ?_, fun a ↦ ⟨hB.1.compl a, ?_, ?_⟩⟩
  · have hd := @inf_sup_left L hB.1.toDistribLattice x y z
    change hB.1.inf x (hB.1.sup y z) = hB.1.sup (hB.1.inf x y) (hB.1.inf x z) at hd
    simpa only [hsup, hinf] using hd
  · have ht : hB.1.top ≤ hB.1.sup a (hB.1.compl a) := (hle _ _).mp (hB.1.top_le_sup_compl a)
    rw [hsup] at ht
    exact top_le_iff.mp (((hle _ _).mp (hB.1.le_top (⊤ : L))).trans ht)
  · have hb : hB.1.inf a (hB.1.compl a) ≤ hB.1.bot := (hle _ _).mp (hB.1.inf_compl_le_bot a)
    rw [hinf] at hb
    exact le_bot_iff.mp (hb.trans ((hle _ _).mp (hB.1.bot_le (⊥ : L))))

private lemma isAbsolutelyConnected_of_isAtom_of_booleanAlgebra {L : Type*} [CompleteLattice L]
    (hB : { B : BooleanAlgebra L // B.toDistribLattice.toLattice = CompleteLattice.toLattice })
    {a : L} (ha : IsAtom a) : IsAbsolutelyConnected a := by
  obtain ⟨hdistrib, hcompl⟩ := booleanAlgebra_compat hB
  obtain ⟨c, hac_sup, hac_inf⟩ := hcompl a
  refine IsCompleteSupPrime.isAbsolutelyConnected (isCompleteSupPrime_iff.mpr fun {S} haS ↦ ?_)
  by_contra! hall
  have hSc : ∀ s ∈ S, s ≤ c := fun s hs ↦ by
    have has_bot : s ⊓ a = ⊥ := inf_comm s a ▸
      ha.2 (a ⊓ s) (lt_of_le_of_ne inf_le_left fun heq ↦ hall s hs (heq ▸ inf_le_right))
    have hcalc : s = s ⊓ c := by
      nth_rw 1 [← inf_top_eq s]
      rw [← hac_sup, hdistrib s a c, has_bot, bot_sup_eq]
    exact hcalc.le.trans inf_le_right
  exact ha.1 ((inf_eq_left.mpr (haS.trans (sSup_le hSc))).symm.trans hac_inf)

/-- In an atomistic complete lattice (`[CompleteLattice L] [IsAtomistic L]`), every absolutely
connected element is an atom. -/
theorem isAtom_of_isAbsolutelyConnected_of_isAtomistic {L : Type*} [CompleteLattice L]
    [IsAtomistic L] {a : L} (ha : IsAbsolutelyConnected a) : IsAtom a := by
  let S : Set L := {s : L | IsAtom s ∧ s ≤ a}
  have hS_dis : IsTotallyMailDisconnectedIn {x : L | x ≠ ⊥} S := by
    rw [isTotallyMailDisconnectedIn_ne_bot_iff]
    refine ⟨fun s hs ↦ hs.1.1, fun s₁ hs₁ s₂ hs₂ hne ↦ disjoint_iff.mpr ?_⟩
    rcases hs₁.1.le_iff.mp (inf_le_left (b := s₂)) with hbot | heq
    · exact hbot
    · exact ((hs₂.1.le_iff.mp (heq ▸ inf_le_right)).elim (fun hb ↦ absurd hb hs₁.1.1)
        (fun h ↦ absurd h hne))
  obtain ⟨s, hsS, has⟩ := isAbsolutelyConnected_iff.mp ha hS_dis (sSup_atoms_le_eq a).ge
  exact (le_antisymm has hsS.2) ▸ hsS.1

/-- In any complete atomic Boolean algebra `B`, an element is absolutely connected if and only if
it is an atom. -/
theorem caba_isAbsolutelyConnected_iff_isAtom {B : Type*} [CompleteAtomicBooleanAlgebra B]
    {a : B} : IsAbsolutelyConnected a ↔ IsAtom a :=
  ⟨isAtom_of_isAbsolutelyConnected_of_isAtomistic,
    isAbsolutelyConnected_of_isAtom_of_booleanAlgebra ⟨inferInstance, rfl⟩⟩

/-- In a complete atomic Boolean algebra `B`, `absolutelyConnectedSet B` equals `{a | IsAtom a}`. -/
theorem caba_absolutelyConnectedSet (B : Type*) [CompleteAtomicBooleanAlgebra B] :
    absolutelyConnectedSet B = {a : B | IsAtom a} :=
  Set.ext fun _ ↦ caba_isAbsolutelyConnected_iff_isAtom

/-- Every complete atomic Boolean algebra `B` is an absolute connectivity lattice with respect to
`absolutelyConnectedSet B`. -/
theorem caba_isAbsoluteConnectivity (B : Type*) [CompleteAtomicBooleanAlgebra B] :
    IsAbsoluteConnectivity (absolutelyConnectedSet B) := by
  refine isAbsoluteConnectivity_absolutelyConnectedSet_of_isCl2 (isCl2_iff.mpr fun b ↦ ?_)
  obtain ⟨S, hbS, hS⟩ := eq_sSup_atoms b
  exact ⟨S, fun a ha ↦ (caba_absolutelyConnectedSet B).symm ▸ hS a ha, hbS⟩

/-- In any complete atomic Boolean algebra `B`, the chainmail `↥(absolutelyConnectedSet B)` of
absolutely connected elements is totally mail-disconnected. -/
theorem caba_isTotallyMailDisconnected_absolutelyConnectedSet (B : Type*)
    [CompleteAtomicBooleanAlgebra B] :
    IsTotallyMailDisconnected (Set.univ : Set ↥(absolutelyConnectedSet B)) :=
  isTotallyMailDisconnected_univ_iff_forall_le_imp_eq.mpr fun x y hxy ↦
    Subtype.ext (((caba_isAbsolutelyConnected_iff_isAtom.mp y.2).le_iff.mp hxy).resolve_left
      (caba_isAbsolutelyConnected_iff_isAtom.mp x.2).1)

/-- If `(L, C)` is an absolute connectivity lattice whose chainmail `↥C` of absolutely connected
elements is totally mail-disconnected, then `L` is order-isomorphic to the powerset `Set ↥C`. -/
def orderIsoSetOfIsAbsoluteConnectivityOfTotallyMailDisconnected {L : Type*} [CompleteLattice L]
    {C : Set L} (hC : IsAbsoluteConnectivity C)
    (hdis : IsTotallyMailDisconnected (Set.univ : Set ↥C)) :
    L ≃o Set ↥C :=
  hC.connAdjOrderIso.symm.trans (exteriorOrderIsoSetOfTotallyMailDisconnected hdis)

/-- Transports a `CompleteAtomicBooleanAlgebra` structure along an order isomorphism `e : L ≃o B`
in the same universe while preserving the existing `CompleteLattice L` structure definitionally. -/
@[instance_reducible]
noncomputable def completeAtomicBooleanAlgebraOfOrderIso.{u} {L B : Type u} [CompleteLattice L]
    [CompleteAtomicBooleanAlgebra B] (e : L ≃o B) :
    CompleteAtomicBooleanAlgebra L where
  __ := ‹CompleteLattice L›
  le_sup_inf x y z := e.map_rel_iff.mp (by simp [e.map_inf, e.map_sup, le_sup_inf])
  compl a := e.symm (e a)ᶜ
  sdiff a b := a ⊓ e.symm (e b)ᶜ
  himp a b := b ⊔ e.symm (e a)ᶜ
  inf_compl_le_bot x := e.map_rel_iff.mp (by simp [e.map_inf])
  top_le_sup_compl x := e.map_rel_iff.mp (by simp [e.map_sup])
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl
  iInf_iSup_eq f := e.injective (by simp [map_iInf, map_iSup, iInf_iSup_eq])

/-- The `CompleteLattice` underlying `completeAtomicBooleanAlgebraOfOrderIso e` coincides
definitionally with the ambient `CompleteLattice L`. -/
@[simp]
theorem completeAtomicBooleanAlgebraOfOrderIso_toCompleteLattice.{u} {L B : Type u}
    [CompleteLattice L] [CompleteAtomicBooleanAlgebra B] (e : L ≃o B) :
    (completeAtomicBooleanAlgebraOfOrderIso e).toCompleteBooleanAlgebra.toCompleteLattice =
      ‹CompleteLattice L› := rfl

/-- Any complete lattice `L` admitting an absolute connectivity `C` with `↥C` totally
mail-disconnected inherits a `CompleteAtomicBooleanAlgebra` structure extending its ambient
`CompleteLattice L`. -/
noncomputable def completeAtomicBooleanAlgebraOfIsAbsoluteConnectivityOfTotallyMailDisconnected
    {L : Type*} [CompleteLattice L] {C : Set L} (hC : IsAbsoluteConnectivity C)
    (hdis : IsTotallyMailDisconnected (Set.univ : Set ↥C)) :
    { B : CompleteAtomicBooleanAlgebra L //
      B.toCompleteBooleanAlgebra.toCompleteLattice = ‹CompleteLattice L› } :=
  ⟨completeAtomicBooleanAlgebraOfOrderIso
      (orderIsoSetOfIsAbsoluteConnectivityOfTotallyMailDisconnected hC hdis), rfl⟩

end TotallyDisconnectedAndCABA

/-! ### 4. Atoms, Atomistic Complete Lattices, and Boolean Algebras -/

section AtomisticCharacterization

/-- Whenever `L` is well-founded with respect to `absolutelyConnectedSet L`
(`IsCl1Half (absolutelyConnectedSet L)`), every atom of `L` is absolutely connected. -/
theorem IsCl1Half.isAbsolutelyConnected_of_isAtom {L : Type*} [CompleteLattice L]
    (h15 : IsCl1Half (absolutelyConnectedSet L)) {a : L} (ha : IsAtom a) :
    IsAbsolutelyConnected a := by
  obtain ⟨c, hc, hca⟩ := isCl1Half_iff.mp h15 ha.1
  have hc_abs : IsAbsolutelyConnected c := mem_absolutelyConnectedSet_iff.mp hc
  exact (ha.le_iff.mp hca).resolve_left hc_abs.ne_bot ▸ hc_abs

/-- For any atomistic complete lattice `L` (`[CompleteLattice L] [IsAtomistic L]`), the following
four conditions are equivalent:
1. `(L, absolutelyConnectedSet L)` is an absolute connectivity lattice;
2. absolutely connected elements of `L` coincide with atoms of `L`;
3. `L` admits a `BooleanAlgebra` structure extending its underlying `Lattice`;
4. `L` admits a `CompleteAtomicBooleanAlgebra` structure extending its `CompleteLattice`. -/
theorem isAtomistic_absoluteConnectivity_tfae (L : Type*) [CompleteLattice L] [IsAtomistic L] :
    List.TFAE
      [IsAbsoluteConnectivity (absolutelyConnectedSet L),
       ∀ a : L, IsAbsolutelyConnected a ↔ IsAtom a,
       Nonempty { B : BooleanAlgebra L //
         B.toDistribLattice.toLattice = CompleteLattice.toLattice },
       Nonempty { B : CompleteAtomicBooleanAlgebra L //
         B.toCompleteBooleanAlgebra.toCompleteLattice = ‹CompleteLattice L› }] := by
  have h21 : (∀ a : L, IsAbsolutelyConnected a ↔ IsAtom a) →
      IsAbsoluteConnectivity (absolutelyConnectedSet L) := fun hiff ↦ by
    refine isAbsoluteConnectivity_absolutelyConnectedSet_of_isCl2 (isCl2_iff.mpr fun b ↦ ?_)
    obtain ⟨S, hbS, hS⟩ := eq_sSup_atoms b
    exact ⟨S, fun a ha ↦ (hiff a).mpr (hS a ha), hbS⟩
  tfae_have 1 → 2 := fun habs a ↦
    ⟨isAtom_of_isAbsolutelyConnected_of_isAtomistic,
      habs.isCl2_absolutelyConnectedSet.isCl1Half.isAbsolutelyConnected_of_isAtom⟩
  tfae_have 2 → 1 := h21
  tfae_have 2 → 4 := fun hiff ↦ by
    have hdis : IsTotallyMailDisconnected (Set.univ : Set ↥(absolutelyConnectedSet L)) :=
      isTotallyMailDisconnected_univ_iff_forall_le_imp_eq.mpr fun x y hxy ↦
        Subtype.ext (((hiff y.1).mp y.2 |>.le_iff.mp hxy).resolve_left ((hiff x.1).mp x.2).1)
    exact ⟨completeAtomicBooleanAlgebraOfIsAbsoluteConnectivityOfTotallyMailDisconnected
      (h21 hiff) hdis⟩
  tfae_have 4 → 3 := fun ⟨⟨B, hB⟩⟩ ↦
    ⟨⟨B.toCompleteBooleanAlgebra.toBooleanAlgebra, by
      change B.toCompleteBooleanAlgebra.toCompleteLattice.toLattice = CompleteLattice.toLattice
      rw [hB]⟩⟩
  tfae_have 3 → 2 := fun ⟨hB⟩ _ ↦
    ⟨isAtom_of_isAbsolutelyConnected_of_isAtomistic,
      isAbsolutelyConnected_of_isAtom_of_booleanAlgebra hB⟩
  tfae_finish

/-- Even under `[IsAtomic L]`, any complete lattice `L` admitting a `BooleanAlgebra` structure
compatible with its `Lattice` is automatically atomistic (`IsAtomistic L`). -/
theorem isAtomistic_of_isAtomic_of_booleanAlgebra {L : Type*} [CompleteLattice L] [IsAtomic L]
    (hB : { B : BooleanAlgebra L // B.toDistribLattice.toLattice = CompleteLattice.toLattice }) :
    IsAtomistic L := by
  obtain ⟨hdistrib, hcompl⟩ := booleanAlgebra_compat hB
  let S : L → Set L := fun b ↦ {a : L | IsAtom a ∧ a ≤ b}
  refine CompleteLattice.isAtomistic_iff.mpr fun b ↦ ⟨S b, ?_, fun _ h ↦ h.1⟩
  let u : L := sSup (S b)
  have hub : u ≤ b := sSup_le fun _ ha ↦ ha.2
  obtain ⟨uc, hu_sup, hu_inf⟩ := hcompl u
  have hd_bot : b ⊓ uc = ⊥ := by
    rcases eq_bot_or_exists_atom_le (b ⊓ uc) with h | ⟨a, ha, had⟩
    · exact h
    · have hau : a ≤ u := le_sSup (s := S b) ⟨ha, had.trans inf_le_left⟩
      exact False.elim
        (ha.1 (le_bot_iff.mp ((le_inf hau (had.trans inf_le_right)).trans hu_inf.le)))
  nth_rw 1 [← inf_top_eq b]
  rw [← hu_sup, hdistrib b u uc, inf_eq_right.mpr hub, hd_bot, sup_bot_eq]

/-- In the 3-element chain `Fin 3`, the set of absolutely connected elements is `{1, 2}`. -/
theorem fin_three_absolutelyConnectedSet :
    absolutelyConnectedSet (Fin 3) = {(1 : Fin 3), 2} := by
  ext a
  simp only [mem_absolutelyConnectedSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ha ↦ by have h := ha.ne_bot; fin_cases a <;> first | exact absurd rfl h | decide, ?_⟩
  rintro (rfl | rfl) <;>
  · refine isAbsolutelyConnected_iff.mpr fun S hS hle ↦ ?_
    rcases S.eq_empty_or_nonempty with rfl | ⟨s, hsS⟩
    · rw [sSup_empty] at hle; exact absurd hle (by decide)
    · have hS_eq : S = {s} := Set.Subset.antisymm (fun t htS ↦ Set.mem_singleton_iff.mpr ?_)
        (Set.singleton_subset_iff.mpr hsS)
      · rw [hS_eq, sSup_singleton] at hle; exact ⟨s, hsS, hle⟩
      · have ht_ne : t ≠ 0 := (isTotallyMailDisconnectedIn_iff.mp hS).1 htS
        have hs_ne : s ≠ 0 := (isTotallyMailDisconnectedIn_iff.mp hS).1 hsS
        have h1t : (1 : Fin 3) ≤ t := by fin_cases t <;> simp_all
        have h1s : (1 : Fin 3) ≤ s := by fin_cases s <;> simp_all
        exact (isTotallyMailDisconnectedIn_iff.mp hS).2 htS hsS ⟨1, by decide, h1t, h1s⟩

/-- The 3-element chain `Fin 3` is an absolute connectivity lattice with respect to
`absolutelyConnectedSet (Fin 3)`. -/
theorem fin_three_isAbsoluteConnectivity :
    IsAbsoluteConnectivity (absolutelyConnectedSet (Fin 3)) := by
  refine isAbsoluteConnectivity_absolutelyConnectedSet_of_isCl2 (isCl2_iff.mpr fun x ↦ ?_)
  rw [fin_three_absolutelyConnectedSet]
  fin_cases x
  exacts [⟨∅, Set.empty_subset _, sSup_empty.symm⟩,
    ⟨{1}, Set.singleton_subset_iff.mpr (Or.inl rfl), sSup_singleton.symm⟩,
    ⟨{2}, Set.singleton_subset_iff.mpr (Or.inr rfl), sSup_singleton.symm⟩]

/-- Separation on `Fin 3` between `IsAtomic` and `IsAtomistic`: `Fin 3` is atomic (`IsAtomic`) and
an absolute connectivity lattice, yet `2 : Fin 3` is absolutely connected without being an atom and
`Fin 3` admits no `BooleanAlgebra` structure. -/
theorem fin_three_isAtomic_and_isAbsoluteConnectivity_not_atoms_not_booleanAlgebra :
    IsAtomic (Fin 3) ∧
      IsAbsoluteConnectivity (absolutelyConnectedSet (Fin 3)) ∧
      ¬ (∀ a : Fin 3, IsAbsolutelyConnected a ↔ IsAtom a) ∧
      IsEmpty (BooleanAlgebra (Fin 3)) := by
  refine ⟨inferInstance, fin_three_isAbsoluteConnectivity, fun hiff ↦ ?_,
    BooleanAlgebra.isEmpty_booleanAlgebra_fin_three⟩
  have h2_abs : IsAbsolutelyConnected (2 : Fin 3) := by
    rw [← mem_absolutelyConnectedSet_iff, fin_three_absolutelyConnectedSet]; exact Or.inr rfl
  exact absurd (((hiff 2).mp h2_abs).2 1 (by decide)) (by decide)

end AtomisticCharacterization

/-! ### 5. Eleven-Element Non-Distributive Exterior `Exterior SevenElemChainmail` -/

section ExteriorSevenElemChainmail

/-- Exact classification of the 11 totally mail-disconnected subsets of `SevenElemChainmail`: the
empty set, the 7 singletons, and the three two-element sets `{e1, e4}`, `{e2, e4}`, `{e3, e4}`. -/
theorem exterior_sevenElemChainmail_coe_iff {S : Set SevenElemChainmail} :
    IsTotallyMailDisconnected S ↔
      S = ∅ ∨ (∃ x : SevenElemChainmail, S = {x}) ∨
        S = {.e1, .e4} ∨ S = {.e2, .e4} ∨ S = {.e3, .e4} := by
  have hpair : ∀ x : SevenElemChainmail, ¬ (SevenElemChainmail.e4 ≤ x) →
      IsTotallyMailDisconnected ({x, .e4} : Set SevenElemChainmail) :=
    fun x hnot4 u hu v hv ⟨q, hqu, hqv⟩ ↦ by
      have hne : ∀ q : SevenElemChainmail, q ≤ .e4 → q = .e4 := fun q hq ↦ by
        cases q <;> revert hq <;> decide
      rcases hu with rfl | hu4 <;> rcases hv with rfl | hv4
      · rfl
      · cases Set.mem_singleton_iff.mp hv4; exact absurd (hne q hqv ▸ hqu) hnot4
      · cases Set.mem_singleton_iff.mp hu4; exact absurd (hne q hqu ▸ hqv) hnot4
      · cases Set.mem_singleton_iff.mp hu4; cases Set.mem_singleton_iff.mp hv4; rfl
  refine ⟨fun hS ↦ ?_, ?_⟩
  · by_cases he4 : SevenElemChainmail.e4 ∈ S
    · by_cases hex : ∃ x ∈ S, x ≠ .e4
      · obtain ⟨x, hxS, hx_ne⟩ := hex
        have hx123 : x = .e1 ∨ x = .e2 ∨ x = .e3 := by
          have hnot4 : ¬ (SevenElemChainmail.e4 ≤ x) := fun h4x ↦
            hx_ne (hS hxS he4 ⟨.e4, h4x, le_rfl⟩)
          cases x <;> revert hx_ne hnot4 <;> decide
        have hS_pair : S = {x, .e4} := Set.ext fun y ↦
          ⟨fun hyS ↦ by
            by_cases hy4 : y = .e4
            · exact Or.inr hy4
            · have h1y : SevenElemChainmail.e1 ≤ y := by cases y <;> revert hy4 <;> decide
              have h1x : SevenElemChainmail.e1 ≤ x := by cases x <;> revert hx_ne <;> decide
              exact Or.inl (hS hyS hxS ⟨.e1, h1y, h1x⟩),
           by rintro (rfl | rfl); exacts [hxS, he4]⟩
        rcases hx123 with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl hS_pair))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hS_pair)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hS_pair)))
      · push Not at hex
        exact Or.inr (Or.inl ⟨.e4,
          Set.Subset.antisymm (fun x hx ↦ hex x hx) (Set.singleton_subset_iff.mpr he4)⟩)
    · rcases S.eq_empty_or_nonempty with rfl | ⟨x, hxS⟩
      · exact Or.inl rfl
      · refine Or.inr (Or.inl ⟨x, Set.Subset.antisymm (fun y hyS ↦ ?_)
          (Set.singleton_subset_iff.mpr hxS)⟩)
        have hy4 : y ≠ .e4 := fun h ↦ he4 (h ▸ hyS)
        have hx4 : x ≠ .e4 := fun h ↦ he4 (h ▸ hxS)
        have h1y : SevenElemChainmail.e1 ≤ y := by cases y <;> revert hy4 <;> decide
        have h1x : SevenElemChainmail.e1 ≤ x := by cases x <;> revert hx4 <;> decide
        exact Set.mem_singleton_iff.mpr (hS hyS hxS ⟨.e1, h1y, h1x⟩)
  · rintro (rfl | ⟨x, rfl⟩ | rfl | rfl | rfl)
    exacts [isTotallyMailDisconnected_empty, isTotallyMailDisconnected_singleton x,
      hpair .e1 (by decide), hpair .e2 (by decide), hpair .e3 (by decide)]

/-- `Exterior SevenElemChainmail` is an absolute connectivity lattice with respect to its set of
absolutely connected elements. -/
theorem exterior_sevenElemChainmail_isAbsoluteConnectivity :
    IsAbsoluteConnectivity (absolutelyConnectedSet (Exterior SevenElemChainmail)) :=
  exterior_isAbsoluteConnectivity SevenElemChainmail

/-- In `Exterior SevenElemChainmail`, `{e2} ⊔ {e3} = {e5}`. -/
theorem exterior_sevenElemChainmail_e2_sup_e3 :
    Exterior.singleton SevenElemChainmail.e2 ⊔ Exterior.singleton .e3 =
      Exterior.singleton .e5 := by
  have hmail : IsMail ({.e2, .e3} : Set SevenElemChainmail) :=
    isMail_pair_iff.mpr ⟨.e1, by decide, by decide⟩
  have hsup := Exterior.sSup_singleton_image_of_isMail hmail sevenElemChainmail_isLUB_e2_e3
  rwa [Set.image_pair, sSup_pair] at hsup

/-- In `Exterior SevenElemChainmail`, `{e4} ⊓ ({e2} ⊔ {e3}) = {e4}`. -/
theorem exterior_sevenElemChainmail_e4_inf_sup :
    Exterior.singleton SevenElemChainmail.e4 ⊓
        (Exterior.singleton .e2 ⊔ Exterior.singleton .e3) =
      Exterior.singleton .e4 := by
  rw [exterior_sevenElemChainmail_e2_sup_e3]
  exact inf_eq_left.mpr (Exterior.singleton_le_singleton_iff.mpr (by decide))

private lemma exterior_sevenElemChainmail_singleton_inf_eq_bot {a b : SevenElemChainmail}
    (hdis : ∀ x : SevenElemChainmail, ¬ (x ≤ a ∧ x ≤ b)) :
    Exterior.singleton a ⊓ Exterior.singleton b = ⊥ := by
  rw [eq_bot_iff, Exterior.le_iff]
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Exterior.le_iff.mp inf_le_left x hx
  obtain ⟨z, hz, hxz⟩ := Exterior.le_iff.mp inf_le_right x hx
  exact False.elim (hdis x ⟨(Exterior.mem_singleton_iff.mp hy) ▸ hxy,
    (Exterior.mem_singleton_iff.mp hz) ▸ hxz⟩)

/-- In `Exterior SevenElemChainmail`, `({e4} ⊓ {e2}) ⊔ ({e4} ⊓ {e3}) = ⊥`. -/
theorem exterior_sevenElemChainmail_inf_sup_inf :
    (Exterior.singleton SevenElemChainmail.e4 ⊓ Exterior.singleton .e2) ⊔
        (Exterior.singleton .e4 ⊓ Exterior.singleton .e3) = ⊥ := by
  have h42 := exterior_sevenElemChainmail_singleton_inf_eq_bot (a := .e4) (b := .e2)
    (fun x ↦ by cases x <;> decide)
  have h43 := exterior_sevenElemChainmail_singleton_inf_eq_bot (a := .e4) (b := .e3)
    (fun x ↦ by cases x <;> decide)
  rw [h42, h43, bot_sup_eq]

/-- `Exterior SevenElemChainmail` fails binary distributivity, witnessed by `{e4}`, `{e2}`, and
`{e3}`. -/
theorem exterior_sevenElemChainmail_not_distrib :
    ∃ x y z : Exterior SevenElemChainmail, x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z) :=
  ⟨Exterior.singleton .e4, Exterior.singleton .e2, Exterior.singleton .e3, by
    rw [exterior_sevenElemChainmail_e4_inf_sup, exterior_sevenElemChainmail_inf_sup_inf]
    exact Exterior.singleton_ne_bot SevenElemChainmail.e4⟩

/-- `Exterior SevenElemChainmail` admits no `Order.Frame` structure extending its canonical
`CompleteLattice` instance. -/
theorem isEmpty_frame_exterior_sevenElemChainmail :
    IsEmpty { F : Order.Frame (Exterior SevenElemChainmail) //
      F.toCompleteLattice = instCompleteLatticeExterior } := by
  refine ⟨fun ⟨F, hCL⟩ ↦ ?_⟩
  obtain ⟨x, y, z, hne⟩ := exterior_sevenElemChainmail_not_distrib
  have hdist : @Min.min _ F.toMin x (@Max.max _ F.toMax y z) =
      @Max.max _ F.toMax (@Min.min _ F.toMin x y) (@Min.min _ F.toMin x z) :=
    @inf_sup_left (Exterior SevenElemChainmail) F.toDistribLattice x y z
  have hsup : ∀ a b : Exterior SevenElemChainmail, @Max.max _ F.toMax a b = a ⊔ b := fun a b ↦
    congrFun (congrFun (congrArg (fun inst : CompleteLattice _ ↦ inst.sup) hCL) a) b
  have hinf : ∀ a b : Exterior SevenElemChainmail, @Min.min _ F.toMin a b = a ⊓ b := fun a b ↦
    congrFun (congrFun (congrArg (fun inst : CompleteLattice _ ↦ inst.inf) hCL) a) b
  simp only [hsup, hinf] at hdist
  exact hne hdist

end ExteriorSevenElemChainmail

/-! ### 6. Adjoining a New Bottom Element (`WithBot L`) -/

section WithBotAbsoluteConnectivity

/-- Scoped `CompleteLattice` structure on `WithBot L` extending the canonical `Lattice`,
`BoundedOrder`, `SupSet`, and `InfSet` instances on `WithBot L` without diamonds. -/
noncomputable scoped instance instCompleteLatticeWithBot (L : Type*) [CompleteLattice L] :
    CompleteLattice (WithBot L) where
  __ := (inferInstance : Lattice (WithBot L))
  __ := (inferInstance : BoundedOrder (WithBot L))
  __ := (inferInstance : SupSet (WithBot L))
  __ := (inferInstance : InfSet (WithBot L))
  isLUB_sSup s := WithBot.isLUB_sSup' (OrderTop.bddAbove s)
  isGLB_sInf s := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [WithBot.sInf_empty]; exact isGLB_empty
    · exact WithBot.isGLB_sInf' hs

private lemma withBot_sSup_eq_coe_of_preimage_nonempty {L : Type*} [CompleteLattice L]
    {S : Set (WithBot L)} (hS : (((↑) : L → WithBot L) ⁻¹' S).Nonempty) :
    sSup S = ((sSup (((↑) : L → WithBot L) ⁻¹' S) : L) : WithBot L) := by
  refine IsLUB.sSup_eq ⟨fun z hz ↦ ?_, fun u hu ↦ ?_⟩
  · cases z with
    | bot => exact bot_le
    | coe y => exact WithBot.coe_le_coe.mpr (le_sSup hz)
  · obtain ⟨y₀, hy₀⟩ := hS
    cases u with
    | bot => exact absurd (le_bot_iff.mp (hu hy₀)) WithBot.coe_ne_bot
    | coe b => exact WithBot.coe_le_coe.mpr (sSup_le fun y hy ↦ WithBot.coe_le_coe.mp (hu hy))

/-- In `WithBot L`, a subset `S` is totally mail-disconnected in `{z | z ≠ ⊥}` if and only if `S`
is empty or a singleton `{(x : WithBot L)}` for some `x : L` (since any two coerced elements share
the common lower bound `((⊥ : L) : WithBot L) ≠ ⊥`). -/
theorem withBot_isTotallyMailDisconnectedIn_ne_bot_iff {L : Type*} [CompleteLattice L]
    {S : Set (WithBot L)} :
    IsTotallyMailDisconnectedIn {z : WithBot L | z ≠ ⊥} S ↔
      S = ∅ ∨ ∃ x : L, S = {(x : WithBot L)} := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · rcases S.eq_empty_or_nonempty with rfl | ⟨z, hzS⟩
    · exact Or.inl rfl
    · obtain ⟨x, rfl⟩ :=
        WithBot.ne_bot_iff_exists.mp ((isTotallyMailDisconnectedIn_iff.mp hS).1 hzS)
      refine Or.inr ⟨x, Set.Subset.antisymm (fun w hwS ↦ ?_) (Set.singleton_subset_iff.mpr hzS)⟩
      obtain ⟨y, rfl⟩ :=
        WithBot.ne_bot_iff_exists.mp ((isTotallyMailDisconnectedIn_iff.mp hS).1 hwS)
      exact Set.mem_singleton_iff.mpr ((isTotallyMailDisconnectedIn_iff.mp hS).2 hwS hzS
        ⟨((⊥ : L) : WithBot L), WithBot.coe_ne_bot,
          WithBot.coe_le_coe.mpr bot_le, WithBot.coe_le_coe.mpr bot_le⟩)
  · rintro (rfl | ⟨x, rfl⟩)
    · exact isTotallyMailDisconnectedIn_empty _
    · exact isTotallyMailDisconnectedIn_iff.mpr ⟨Set.singleton_subset_iff.mpr WithBot.coe_ne_bot,
        fun _ hu _ hv _ ↦ (Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm⟩

/-- In `WithBot L`, the absolutely connected elements are precisely the non-bottom (old) elements
`{z : WithBot L | z ≠ ⊥}`. -/
theorem absolutelyConnectedSet_withBot (L : Type*) [CompleteLattice L] :
    absolutelyConnectedSet (WithBot L) = {z : WithBot L | z ≠ ⊥} := by
  ext z
  simp only [mem_absolutelyConnectedSet_iff, Set.mem_ofPred_eq]
  refine ⟨IsAbsolutelyConnected.ne_bot, fun hz ↦ isAbsolutelyConnected_iff.mpr fun S hS hle ↦ ?_⟩
  rcases withBot_isTotallyMailDisconnectedIn_ne_bot_iff.mp hS with rfl | ⟨x, rfl⟩
  · rw [sSup_empty] at hle; exact absurd (le_bot_iff.mp hle) hz
  · rw [sSup_singleton] at hle; exact ⟨(x : WithBot L), Set.mem_singleton _, hle⟩

/-- For every complete lattice `L`, `(WithBot L, {z | z ≠ ⊥})` is an absolute connectivity
lattice. -/
theorem isAbsoluteConnectivity_withBot (L : Type*) [CompleteLattice L] :
    IsAbsoluteConnectivity {z : WithBot L | z ≠ ⊥} := by
  rw [isAbsoluteConnectivity_iff_eq_absolutelyConnectedSet_and_forall_sSup,
    absolutelyConnectedSet_withBot]
  refine ⟨rfl, fun z ↦ ?_⟩
  cases z with
  | bot => exact ⟨∅, Set.empty_subset _, sSup_empty.symm⟩
  | coe x => exact ⟨{(x : WithBot L)}, Set.singleton_subset_iff.mpr WithBot.coe_ne_bot,
      sSup_singleton.symm⟩

/-- Order isomorphism `WithBot L ≃o Exterior L` sending `⊥` to `⊥` (`∅`) and `(x : WithBot L)` to
`Exterior.singleton x`. -/
noncomputable def withBotOrderIsoExterior (L : Type*) [CompleteLattice L] :
    WithBot L ≃o Exterior L where
  toFun := WithBot.recBotCoe ⊥ Exterior.singleton
  invFun D := @dite (WithBot L) (D : Set L).Nonempty (Classical.propDecidable _)
    (fun h ↦ (h.some : WithBot L)) (fun _ ↦ ⊥)
  left_inv z := by
    classical
    cases z with
    | bot => simp
    | coe x =>
      dsimp only [WithBot.recBotCoe_coe]
      split_ifs with hne
      · exact congrArg WithBot.some (Set.mem_singleton_iff.mp hne.some_mem)
      · exact False.elim (hne ⟨x, rfl⟩)
  right_inv D := by
    classical
    dsimp only
    split_ifs with hne
    · change Exterior.singleton hne.some = D
      refine SetLike.ext fun y ↦ ⟨fun hy ↦ (Exterior.mem_singleton_iff.mp hy) ▸ hne.some_mem,
        fun hy ↦ Exterior.mem_singleton_iff.mpr
          (D.isTotallyMailDisconnected hy hne.some_mem ⟨⊥, bot_le, bot_le⟩)⟩
    · exact SetLike.ext fun y ↦ ⟨False.elim, fun hy ↦ hne ⟨y, hy⟩⟩
  map_rel_iff' {z₁ z₂} := by
    cases z₁ with
    | bot =>
      change (⊥ : Exterior L) ≤ WithBot.recBotCoe ⊥ Exterior.singleton z₂ ↔ ⊥ ≤ z₂
      simp
    | coe x =>
      cases z₂ with
      | bot =>
        change Exterior.singleton x ≤ ⊥ ↔ (x : WithBot L) ≤ ⊥
        exact ⟨fun h ↦ let ⟨_, hy, _⟩ := Exterior.le_iff.mp h x rfl; False.elim hy,
          fun h ↦ absurd (le_bot_iff.mp h) WithBot.coe_ne_bot⟩
      | coe y =>
        change Exterior.singleton x ≤ Exterior.singleton y ↔ (x : WithBot L) ≤ (y : WithBot L)
        rw [Exterior.singleton_le_singleton_iff, WithBot.coe_le_coe]

/-- `withBotOrderIsoExterior L` maps `⊥` to `⊥`. -/
@[simp]
lemma withBotOrderIsoExterior_bot (L : Type*) [CompleteLattice L] :
    withBotOrderIsoExterior L ⊥ = ⊥ := rfl

/-- `withBotOrderIsoExterior L` maps `(x : WithBot L)` to `Exterior.singleton x`. -/
@[simp]
lemma withBotOrderIsoExterior_coe (L : Type*) [CompleteLattice L] (x : L) :
    withBotOrderIsoExterior L (x : WithBot L) = Exterior.singleton x := rfl

private lemma withBot_biSup_inf_eq_coe {L : Type*} [CompleteLattice L] (x : L)
    {S : Set (WithBot L)} {y₀ : L} (hy₀ : (y₀ : WithBot L) ∈ S) :
    (⨆ s ∈ S, (x : WithBot L) ⊓ s) =
      ((⨆ y ∈ (((↑) : L → WithBot L) ⁻¹' S), x ⊓ y : L) : WithBot L) := by
  refine le_antisymm (iSup₂_le fun s hs ↦ ?_) ?_
  · cases s with
    | bot => simp
    | coe y =>
      rw [← WithBot.coe_inf]
      exact WithBot.coe_le_coe.mpr (le_biSup (fun t ↦ x ⊓ t) hs)
  · have hle₀ : ((x ⊓ y₀ : L) : WithBot L) ≤ ⨆ s ∈ S, (x : WithBot L) ⊓ s := by
      rw [WithBot.coe_inf]
      exact le_biSup (fun s ↦ (x : WithBot L) ⊓ s) hy₀
    cases hr : (⨆ s ∈ S, (x : WithBot L) ⊓ s) with
    | bot => exact absurd (le_bot_iff.mp (hr ▸ hle₀)) WithBot.coe_ne_bot
    | coe u =>
      refine WithBot.coe_le_coe.mpr (iSup₂_le fun y hy ↦ WithBot.coe_le_coe.mp ?_)
      rw [WithBot.coe_inf, ← hr]
      exact le_biSup (fun s ↦ (x : WithBot L) ⊓ s) hy

/-- Adjoining a new bottom element preserves and reflects the frame infinite-distributive law:
`WithBot L` satisfies `a ⊓ sSup S = ⨆ s ∈ S, a ⊓ s` if and only if `L` does. -/
theorem withBot_frame_iff (L : Type*) [CompleteLattice L] :
    (∀ (a : WithBot L) (S : Set (WithBot L)), a ⊓ sSup S = ⨆ s ∈ S, a ⊓ s) ↔
      (∀ (a : L) (S : Set L), a ⊓ sSup S = ⨆ s ∈ S, a ⊓ s) := by
  refine ⟨fun hWB a S ↦ ?_, fun hL a S ↦ ?_⟩
  · rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
    · simp
    · let S' : Set (WithBot L) := ((↑) : L → WithBot L) '' S
      have hpre : ((↑) : L → WithBot L) ⁻¹' S' = S :=
        Set.preimage_image_eq S WithBot.coe_injective
      have hlhs : (a : WithBot L) ⊓ sSup S' = ((a ⊓ sSup S : L) : WithBot L) := by
        rw [withBot_sSup_eq_coe_of_preimage_nonempty (hpre ▸ ⟨s₀, hs₀⟩), hpre, ← WithBot.coe_inf]
      have hrhs : (⨆ s' ∈ S', (a : WithBot L) ⊓ s') = ((⨆ s ∈ S, a ⊓ s : L) : WithBot L) := by
        rw [withBot_biSup_inf_eq_coe a (Set.mem_image_of_mem _ hs₀), hpre]
      exact WithBot.coe_injective (hlhs.symm.trans ((hWB (a : WithBot L) S').trans hrhs))
  · cases a with
    | bot => simp
    | coe x =>
      let S₀ : Set L := ((↑) : L → WithBot L) ⁻¹' S
      rcases S₀.eq_empty_or_nonempty with hS₀_emp | ⟨y₀, hy₀⟩
      · have hS_bot : ∀ s ∈ S, s = ⊥ := fun s hs ↦ by
          cases s with
          | bot => rfl
          | coe y => exact False.elim (Set.eq_empty_iff_forall_notMem.mp hS₀_emp y hs)
        rw [le_bot_iff.mp (sSup_le fun s hs ↦ (hS_bot s hs).le), inf_bot_eq,
          le_bot_iff.mp (iSup₂_le fun s hs ↦ by rw [hS_bot s hs, inf_bot_eq])]
      · rw [withBot_sSup_eq_coe_of_preimage_nonempty ⟨y₀, hy₀⟩, ← WithBot.coe_inf, hL x S₀,
          withBot_biSup_inf_eq_coe x hy₀]

/-- `WithBot Lattice.DiamondM3` admits no `Order.Frame` structure extending its canonical
`CompleteLattice` instance. -/
theorem isEmpty_frame_withBot_diamondM3 :
    IsEmpty { F : Order.Frame (WithBot Lattice.DiamondM3) //
      F.toCompleteLattice = instCompleteLatticeWithBot Lattice.DiamondM3 } := by
  refine ⟨fun ⟨F, hCL⟩ ↦ ?_⟩
  have hWB : ∀ (a : WithBot Lattice.DiamondM3) (S : Set (WithBot Lattice.DiamondM3)),
      a ⊓ sSup S = ⨆ s ∈ S, a ⊓ s := fun a S ↦ by
    have hf := @inf_sSup_eq (WithBot Lattice.DiamondM3) F S a
    rwa [hCL] at hf
  have hM3 := (withBot_frame_iff Lattice.DiamondM3).mp hWB .atomA {.atomB, .atomC}
  rw [sSup_pair, iSup_pair] at hM3
  exact absurd hM3 (by decide)

/-- Concrete non-frame absolute connectivity witness via `WithBot`: `WithBot Lattice.DiamondM3`
is an absolute connectivity lattice with respect to its non-bottom elements yet admits no
compatible `Order.Frame` structure. -/
theorem withBot_diamondM3_isAbsoluteConnectivity_and_not_frame :
    IsAbsoluteConnectivity (absolutelyConnectedSet (WithBot Lattice.DiamondM3)) ∧
      IsEmpty { F : Order.Frame (WithBot Lattice.DiamondM3) //
        F.toCompleteLattice = instCompleteLatticeWithBot Lattice.DiamondM3 } :=
  ⟨(absolutelyConnectedSet_withBot Lattice.DiamondM3).symm ▸
      isAbsoluteConnectivity_withBot Lattice.DiamondM3,
    isEmpty_frame_withBot_diamondM3⟩

end WithBotAbsoluteConnectivity

end Papers.arxiv_2501_19226
