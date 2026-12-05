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

public import Papers.arxiv_2501_19226.Defs

import Papers.arxiv_2501_19226.Chainmails

/-!
# General Connectivity Lattices, Taxonomic Equivalences, and Join-Closures

General theory of connectivity lattices, the connectivity Galois adjunction, component
orthogonality, taxonomic equivalences among kernel, well-founded, saturated, degenerate, separated,
typical, Serra, and absolute connectivities, and the join-closure construction `Σ C`, formalizing
Section 3 of *What is connectivity?* by Jean F. Du Plessis, Zurab Janelidze, and
Bernardus A. Wessels (`arXiv:2501.19226`) inside `namespace Papers.arxiv_2501_19226` under
standard Lean axioms.

## Main declarations

- **Components, kernels, connectivity adjunction, and subchainmail characterization:**
  `connComponents_of_mem`, `connKernel_of_mem`, `connComponents_bot_of_mem`,
  `connComponents_bot_of_notMem`, `IsConnectivity.existsUnique_connComponents`,
  `IsConnectivity.isTotallyMailDisconnectedIn_connComponents`,
  `IsConnectivity.isTotallyMailDisconnected_preimage_connComponents`,
  `connAdjRight`, `toAmbientSet_connAdjRight`, `connAdjLeft_connAdjRight`,
  `connAdjRight_coe`, `connAdjRight_connAdjLeft_singleton`,
  `IsConnectivity.galoisConnection`, `eq_connAdjRight_of_galoisConnection`,
  `exists_galoisConnection_connAdjLeft_iff_isSubchainmail`,
  `exists_galoisConnection_connAdjLeft_iff_isConnectivity`.
- **Taxonomic bridges and unique component dominance:**
  `IsTypicalConnectivity.isConnectivity`, `IsSerraConnectivity.isConnectivity`,
  `isConnectivity_iff_forall_existsUnique_connComponents`.
- **Kernel connectivities and their exteriors:**
  `isKernelConnectivity_tfae`, `IsConnectivity.isCl0_iff_forall_sSup_mem`,
  `IsConnectivity.isCl0_iff_forall_connComponents_eq_singleton`,
  `IsConnectivity.isCl0_iff_forall_existsUnique_mem_connComponents`,
  `IsConnectivity.isCl0_iff_forall_connKernel_mem`,
  `IsConnectivity.isKernelConnectivity_iff_forall_sSup_mem`,
  `IsConnectivity.isKernelConnectivity_iff_forall_connComponents_eq_singleton`,
  `IsConnectivity.isKernelConnectivity_iff_forall_existsUnique_mem_connComponents`,
  `IsConnectivity.isKernelConnectivity_iff_forall_connKernel_mem`,
  `isKernelConnectivity_iff_forall_sSup_mem`,
  `IsKernelConnectivity.eq_bot_or_exists_singleton`,
  `IsKernelConnectivity.setOf_exists_toAmbientSet_eq`.
- **`(CL1)` characterization in connectivity lattices:**
  `IsCl1.isTotallyMailDisconnectedIn_connComponents_diff_bot`,
  `IsConnectivity.isCl1_iff_forall_connComponents_diff_bot`,
  `IsConnectivity.isCl1_of_isCl0`, `IsKernelConnectivity.isCl1`.
- **Saturated, well-founded, degenerate, separated, and absolute connectivities:**
  `IsConnectivity.isCl2_iff_forall_connKernel_eq`,
  `isSaturatedConnectivity_iff_forall_connKernel_eq`,
  `IsConnectivity.isCl2_iff_rightInverse_connAdjRight`,
  `IsCl0.isCl1Half`, `IsCl2.isCl1Half`, `IsConnectivity.isCl1_of_isCl1Half`,
  `IsWellFoundedConnectivity.isCl1`, `eq_univ_iff_isConnectivity_and_isCl0_and_isCl2`,
  `isDegenerateConnectivity_iff_isConnectivity_and_isCl0_and_isCl2`,
  `IsConnectivity.isDegenerateConnectivity_iff`,
  `IsWellFoundedConnectivity.isTypicalConnectivity_iff_not_isKernelConnectivity`,
  `IsConnectivity.isSerraConnectivity_iff`,
  `isSerraConnectivity_iff_not_isKernelConnectivity_and_isSaturatedConnectivity`,
  `isCl3_iff_leftInverse_connAdjRight`, `IsSeparatedConnectivity.not_isCl0`,
  `IsSeparatedConnectivity.not_isKernelConnectivity`,
  `IsSeparatedConnectivity.isTypicalConnectivity_of_isWellFoundedConnectivity`,
  `isSeparatedConnectivity_and_isSerraConnectivity_iff_isAbsoluteConnectivity`,
  `IsAbsoluteConnectivity.connAdjOrderIso`.
- **Join-closure `Σ C` (`sigmaSpan`) and `(Σ C, C)` equivalences:**
  `sSup_mem_sigmaSpan`, `instCompleteLatticeSigmaSpan`, `coe_bot_sigmaSpan`,
  `coe_sSup_sigmaSpan`, `coe_sup_sigmaSpan`, `sigmaSpanConn`,
  `sigmaSpanConnOrderIso`, `isConnectivity_iff_sigmaSpanConn`,
  `isSeparatedConnectivity_iff_sigmaSpanConn`, `isKernelConnectivity_iff_sigmaSpanConn`,
  `IsKernelConnectivity.sigmaSpan_eq_self`, `isCl2_sigmaSpanConn`,
  `isCl1Half_sigmaSpanConn`, `IsConnectivity.isCl1_sigmaSpanConn`,
  `sigmaSpan_hollowSet`, `not_isCl1_sigmaSpanConn_hollowSet`,
  `isConnectivity_and_bot_notMem_iff_isSerraConnectivity_sigmaSpanConn`.

## Source correspondence

From `main.tex` (`arXiv:2501.19226`, Section 3, lines 518–748;
standalone examples `\label{exaN}`–`\label{exaZ}` are formalized in `ConnectivityExamples.lean`):
- Components, kernels, and `\label{thmM}` (lines 520–528): `connComponents_of_mem`,
  `connKernel_of_mem`, `connAdjRight`, `IsConnectivity.galoisConnection`,
  `eq_connAdjRight_of_galoisConnection`,
  `exists_galoisConnection_connAdjLeft_iff_isSubchainmail`,
  `exists_galoisConnection_connAdjLeft_iff_isConnectivity`.
- Typical and Serra bridges and `\label{thmV}` (lines 560–566):
  `IsTypicalConnectivity.isConnectivity`, `IsSerraConnectivity.isConnectivity`,
  `isConnectivity_iff_forall_existsUnique_connComponents`.
- `\label{thmT}` and kernel connectivities (lines 570–602): `isKernelConnectivity_tfae`,
  `IsKernelConnectivity.eq_bot_or_exists_singleton`,
  `IsKernelConnectivity.setOf_exists_toAmbientSet_eq`.
- Unlabeled `(CL1)` characterization theorem (lines 610–616):
  `IsConnectivity.isCl1_iff_forall_connComponents_diff_bot`,
  `IsConnectivity.isCl1_of_isCl0`, `IsKernelConnectivity.isCl1`.
- `\label{thmU}` (line 645): `IsConnectivity.isCl2_iff_forall_connKernel_eq`,
  `isSaturatedConnectivity_iff_forall_connKernel_eq`.
- `\label{thmS}` (line 653): `IsCl0.isCl1Half`, `IsCl2.isCl1Half`,
  `IsConnectivity.isCl1_of_isCl1Half`, `IsWellFoundedConnectivity.isCl1`,
  `eq_univ_iff_isConnectivity_and_isCl0_and_isCl2`,
  `isDegenerateConnectivity_iff_isConnectivity_and_isCl0_and_isCl2`.
- `\label{thmR}` (line 671):
  `IsWellFoundedConnectivity.isTypicalConnectivity_iff_not_isKernelConnectivity`,
  `IsConnectivity.isSerraConnectivity_iff`,
  `isSerraConnectivity_iff_not_isKernelConnectivity_and_isSaturatedConnectivity`.
- `\label{thmQ}` and absolute connectivities (lines 679–702):
  `isCl3_iff_leftInverse_connAdjRight`,
  `IsSeparatedConnectivity.not_isKernelConnectivity`,
  `IsSeparatedConnectivity.isTypicalConnectivity_of_isWellFoundedConnectivity`,
  `isSeparatedConnectivity_and_isSerraConnectivity_iff_isAbsoluteConnectivity`,
  `IsAbsoluteConnectivity.connAdjOrderIso`.
- Join-closure `Σ C` bullet list (lines 740–747): `instCompleteLatticeSigmaSpan`,
  `sigmaSpanConn`, `isConnectivity_iff_sigmaSpanConn`,
  `isSeparatedConnectivity_iff_sigmaSpanConn`, `isKernelConnectivity_iff_sigmaSpanConn`,
  `IsKernelConnectivity.sigmaSpan_eq_self`, `isCl2_sigmaSpanConn`,
  `isCl1Half_sigmaSpanConn`, `IsConnectivity.isCl1_sigmaSpanConn`,
  `not_isCl1_sigmaSpanConn_hollowSet`,
  `isConnectivity_and_bot_notMem_iff_isSerraConnectivity_sigmaSpanConn`.

## Formalization Notes

In `main.tex` (`arXiv:2501.19226`, Section 3, lines 746–747):
- **Statement discrepancy on unconditional `(CL1)` for `(Σ C, C)` (line 746):** For an arbitrary
  subset $\mathcal{C} \subseteq L$ of a complete lattice $L$, line 746 states that `(CL2)` "and
  hence `(CL1½)` and `(CL1)` will always hold for $(\Sigma\mathcal{C}, \mathcal{C})$". Conditions
  `(CL2)` and `(CL1½)` indeed hold unconditionally for every subset $\mathcal{C} \subseteq L$
  (`isCl2_sigmaSpanConn`, `isCl1Half_sigmaSpanConn`), whereas deducing `(CL1)` from
  `(CL1½)` uses that $\mathcal{C}$ is a connectivity (`IsConnectivity.isCl1_sigmaSpanConn`).
  Without `IsConnectivity C`, `(CL1)` can fail for $(\Sigma\mathcal{C}, \mathcal{C})$: in the
  six-element lattice `SixElemPreconnLattice` with hollow-node subset
  `hollowSet = {.n2, .n3, .n4, .n6}`, one has `sigmaSpan hollowSet = Set.univ`
  (`sigmaSpan_hollowSet`), yet `{.n3, .n4}` is bounded below by `.n2 ≠ ⊥` with supremum
  `.n5 ∉ hollowSet`, refuting `IsCl1 (sigmaSpanConn hollowSet)`
  (`not_isCl1_sigmaSpanConn_hollowSet`). Because both sides of the concluding equivalence on
  lines 746–747 entail `IsConnectivity C` (via `IsSerraConnectivity.isConnectivity` and
  `isConnectivity_iff_sigmaSpanConn`), that equivalence holds unchanged
  (`isConnectivity_and_bot_notMem_iff_isSerraConnectivity_sigmaSpanConn`).
- **Typographical notation on line 747:** Line 747 writes `$0 \neq \mathcal{C}$` in place of
  `$0 \notin \mathcal{C}$` (`(⊥ : L) ∉ C`).
-/

@[expose] public section

namespace Papers.arxiv_2501_19226

open scoped Papers.arxiv_2501_19226

/-! ### 1. Component API, Bundled Connectivity Adjunction, and Subchainmail Characterization -/

section ComponentAPIAndAdjunction
variable {L : Type*} [CompleteLattice L]

/-- Every connected element `c ∈ C` has `{c}` as its set of `C`-components. -/
theorem connComponents_of_mem {C : Set L} {c : L} (hc : c ∈ C) : connComponents C c = {c} := by
  ext y
  rw [mem_connComponents_iff, Set.mem_singleton_iff]
  exact ⟨fun hy ↦ le_antisymm hy.prop.2 (hy.le_of_ge ⟨hc, le_rfl⟩ hy.prop.2),
    fun hy ↦ hy.symm ▸ ⟨⟨hc, le_rfl⟩, fun _ hz _ ↦ hz.2⟩⟩

/-- Every connected element `c ∈ C` equals its own `C`-kernel. -/
theorem connKernel_of_mem {C : Set L} {c : L} (hc : c ∈ C) : connKernel C c = c := by
  rw [connKernel_def, connComponents_of_mem hc, sSup_singleton]

/-- When `⊥ ∈ C`, the set of `C`-components of `⊥` is `{⊥}`. -/
theorem connComponents_bot_of_mem {C : Set L} (h : (⊥ : L) ∈ C) : connComponents C ⊥ = {⊥} :=
  connComponents_of_mem h

/-- When `⊥ ∉ C`, the bottom element `⊥` has no `C`-components. -/
theorem connComponents_bot_of_notMem {C : Set L} (h : (⊥ : L) ∉ C) : connComponents C ⊥ = ∅ := by
  ext y
  simp only [mem_connComponents_iff, Set.mem_empty_iff_false, iff_false]
  intro hy
  exact h ((le_bot_iff.mp hy.prop.2) ▸ hy.prop.1)

private lemma mailJoinedIn_component_self {Q : Type*} [PartialOrder Q] {S : Set Q} {c d : Q}
    (hcS : c ∈ S) (hcd : MailJoinedIn S c d) :
    MailJoinedIn {w : Q | MailJoinedIn S c w} c d := by
  let M : Set Q := {w : Q | MailJoinedIn S c w}
  have hcM : c ∈ M := MailJoinedIn.refl hcS
  obtain ⟨-, -, hrt⟩ := mailJoinedIn_iff_reflTransGen.mp hcd
  refine mailJoinedIn_iff_reflTransGen.mpr ⟨hcM, hcd, ?_⟩
  induction hrt with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v hcu huv ih =>
    have huM : u ∈ M := mailJoinedIn_iff_reflTransGen.mpr ⟨hcS, huv.1, hcu⟩
    have hvM : v ∈ M := mailJoinedIn_iff_reflTransGen.mpr ⟨hcS, huv.2.1, hcu.tail huv⟩
    exact (ih huM).tail ⟨huM, hvM, huv.2.2⟩

/-- In a connectivity lattice `(L, C)`, every connected element `c ∈ C` with `c ≤ x` lies below a
unique `C`-component of `x`. -/
theorem IsConnectivity.existsUnique_connComponents {C : Set L} (hC : IsConnectivity C) {x c : L}
    (hc : c ∈ C) (hcx : c ≤ x) : ∃! m, m ∈ connComponents C x ∧ c ≤ m := by
  have hsub : IsSubchainmail C := isConnectivity_iff.mp hC
  let c₀ : ↥C := ⟨c, hc⟩
  let S : Set ↥C := {d : ↥C | (d : L) ≤ x}
  have hc₀S : c₀ ∈ S := hcx
  let M : Set ↥C := {d : ↥C | MailJoinedIn S c₀ d}
  have hc₀M : c₀ ∈ M := MailJoinedIn.refl hc₀S
  have hM_conn : IsMailConnected M :=
    isMailConnected_iff.mpr ⟨⟨c₀, hc₀M⟩, fun u hu v hv ↦
      (mailJoinedIn_component_self hc₀S hu).symm.trans (mailJoinedIn_component_self hc₀S hv)⟩
  obtain ⟨m, hmC, hm_lub⟩ := isSubchainmail_iff.mp hsub hM_conn
  have hcm : c ≤ m := hm_lub.1 ⟨c₀, hc₀M, rfl⟩
  have hmx : m ≤ x := hm_lub.2 (by rintro _ ⟨_, hdM, rfl⟩; exact hdM.mem_right)
  have hdom : ∀ y ∈ C, y ≤ x → c ≤ y → y ≤ m := fun y hyC hyx hcy ↦
    hm_lub.1 ⟨⟨y, hyC⟩, mailJoinedIn_iff_reflTransGen.mpr
      ⟨hc₀S, hyx, Relation.ReflTransGen.single ⟨hc₀S, hyx, c₀, le_rfl, hcy⟩⟩, rfl⟩
  have hm_comp : m ∈ connComponents C x :=
    mem_connComponents_iff.mpr ⟨⟨hmC, hmx⟩, fun y ⟨hyC, hyx⟩ hmy ↦ hdom y hyC hyx (hcm.trans hmy)⟩
  refine ⟨m, ⟨hm_comp, hcm⟩, fun m' ⟨hm'comp, hcm'⟩ ↦ ?_⟩
  have hm' := mem_connComponents_iff.mp hm'comp
  have hm'm : m' ≤ m := hdom m' hm'.prop.1 hm'.prop.2 hcm'
  exact le_antisymm hm'm (hm'.le_of_ge ⟨hmC, hmx⟩ hm'm)

/-- In a connectivity lattice `(L, C)`, `connComponents C x` is totally mail-disconnected in `C`. -/
theorem IsConnectivity.isTotallyMailDisconnectedIn_connComponents {C : Set L}
    (hC : IsConnectivity C) (x : L) : IsTotallyMailDisconnectedIn C (connComponents C x) := by
  refine isTotallyMailDisconnectedIn_iff.mpr ⟨connComponents_subset C x, ?_⟩
  intro u hu v hv ⟨q, hqC, hqu, hqv⟩
  obtain ⟨_, -, huniq⟩ := hC.existsUnique_connComponents hqC (hqu.trans (connComponents_le hu))
  exact (huniq u ⟨hu, hqu⟩).trans (huniq v ⟨hv, hqv⟩).symm

/-- In a connectivity lattice `(L, C)`, the preimage `Subtype.val ⁻¹' connComponents C x` in `↥C`
is totally mail-disconnected. -/
theorem IsConnectivity.isTotallyMailDisconnected_preimage_connComponents {C : Set L}
    (hC : IsConnectivity C) (x : L) :
    IsTotallyMailDisconnected (Subtype.val ⁻¹' connComponents C x : Set ↥C) :=
  (isTotallyMailDisconnectedIn_iff_preimage.mp (hC.isTotallyMailDisconnectedIn_connComponents x)).2

/-- Bundled right Galois adjoint `L → Exterior ↥C` of the connectivity adjunction, sending `x : L`
to its totally mail-disconnected set of `C`-components in `↥C`. -/
def connAdjRight {C : Set L} (hC : IsConnectivity C) (x : L) : Exterior ↥C :=
  ⟨Subtype.val ⁻¹' connComponents C x, hC.isTotallyMailDisconnected_preimage_connComponents x⟩
lemma connAdjRight_def {C : Set L} (hC : IsConnectivity C) (x : L) :
    connAdjRight hC x =
      ⟨Subtype.val ⁻¹' connComponents C x,
        hC.isTotallyMailDisconnected_preimage_connComponents x⟩ := rfl
@[simp] lemma coe_connAdjRight {C : Set L} (hC : IsConnectivity C) (x : L) :
    ((connAdjRight hC x : Exterior ↥C) : Set ↥C) = Subtype.val ⁻¹' connComponents C x := rfl
@[simp, grind =] lemma mem_connAdjRight_iff {C : Set L} {hC : IsConnectivity C} {x : L} {c : ↥C} :
    c ∈ connAdjRight hC x ↔ (c : L) ∈ connComponents C x := Iff.rfl
@[simp, grind =] lemma toAmbientSet_connAdjRight {C : Set L} (hC : IsConnectivity C) (x : L) :
    (connAdjRight hC x).toAmbientSet = connComponents C x := by
  ext y; simp only [Exterior.mem_toAmbientSet_iff, mem_connAdjRight_iff]
  exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨connComponents_subset C x hy, hy⟩⟩
@[simp] lemma connAdjLeft_connAdjRight {C : Set L} (hC : IsConnectivity C) (x : L) :
    connAdjLeft C (connAdjRight hC x) = connKernel C x := by
  rw [connAdjLeft_def, toAmbientSet_connAdjRight, connKernel_def]
@[simp] lemma connAdjRight_coe {C : Set L} (hC : IsConnectivity C) (c : ↥C) :
    connAdjRight hC (c : L) = Exterior.singleton c := by
  apply Exterior.toAmbientSet_injective
  rw [toAmbientSet_connAdjRight, connComponents_of_mem c.2, Exterior.toAmbientSet_singleton]

/-- On singleton exteriors `Exterior.singleton c`, `connAdjRight hC` is a left inverse to
`connAdjLeft C`. -/
lemma connAdjRight_connAdjLeft_singleton {C : Set L} (hC : IsConnectivity C) (c : ↥C) :
    connAdjRight hC (connAdjLeft C (Exterior.singleton c)) = Exterior.singleton c := by simp

/-- The connectivity Galois adjunction `connAdjLeft C ⊣ connAdjRight hC` between `Exterior ↥C` and
`L` associated to a connectivity `hC : IsConnectivity C`. -/
theorem IsConnectivity.galoisConnection {C : Set L} (hC : IsConnectivity C) :
    GaloisConnection (connAdjLeft C) (connAdjRight hC) := by
  intro D x
  rw [connAdjLeft_def, Exterior.le_iff_toAmbientSet, toAmbientSet_connAdjRight]
  refine ⟨fun h c hcD ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨m, ⟨hm, hcm⟩, -⟩ :=
      hC.existsUnique_connComponents (D.toAmbientSet_subset hcD) ((le_sSup hcD).trans h)
    exact ⟨m, hm, hcm⟩
  · refine sSup_le fun c hcD ↦ ?_
    obtain ⟨m, hm, hcm⟩ := h c hcD
    exact hcm.trans (connComponents_le hm)

/-- Any right Galois adjoint to `connAdjLeft C` on a connectivity lattice `(L, C)` coincides with
`connAdjRight hC`. -/
theorem eq_connAdjRight_of_galoisConnection {C : Set L} (hC : IsConnectivity C)
    {R : L → Exterior ↥C} (hR : GaloisConnection (connAdjLeft C) R) :
    R = connAdjRight hC := by
  funext x
  exact le_antisymm (hC.galoisConnection.le_iff_le.mp (hR.l_u_le x))
    (hR.le_iff_le.mp (hC.galoisConnection.l_u_le x))

/-- The join map `connAdjLeft C : Exterior ↥C → L` admits a right Galois adjoint if and only if `C`
is a subchainmail of `L`. -/
theorem exists_galoisConnection_connAdjLeft_iff_isSubchainmail {C : Set L} :
    (∃ R : L → Exterior ↥C, GaloisConnection (connAdjLeft C) R) ↔ IsSubchainmail C := by
  refine ⟨fun ⟨R, hR⟩ ↦ isSubchainmail_iff_forall_isMail_exists.mpr fun M hM ↦ ?_,
    fun hsub ↦ ⟨connAdjRight (isConnectivity_iff.mpr hsub),
      (isConnectivity_iff.mpr hsub).galoisConnection⟩⟩
  obtain ⟨⟨m₀, hm₀⟩, q, hq⟩ := isMail_iff.mp hM
  let x : L := sSup ((↑) '' M : Set L)
  have hsing_le : ∀ m ∈ M, Exterior.singleton m ≤ R x := fun m hm ↦
    hR.le_iff_le.mp ((connAdjLeft_singleton C m).trans_le (le_sSup ⟨m, hm, rfl⟩))
  obtain ⟨y₀, hy₀, hm₀y₀⟩ :=
    Exterior.le_iff.mp (hsing_le m₀ hm₀) m₀ (Exterior.mem_singleton_iff.mpr rfl)
  have hupper : ∀ m ∈ M, (m : L) ≤ (y₀ : L) := fun m hm ↦ by
    obtain ⟨y, hy, hmy⟩ :=
      Exterior.le_iff.mp (hsing_le m hm) m (Exterior.mem_singleton_iff.mpr rfl)
    have hyeq : y = y₀ := (R x).isTotallyMailDisconnected hy hy₀
      ⟨q, (hq m hm).trans hmy, (hq m₀ hm₀).trans hm₀y₀⟩
    exact Subtype.coe_le_coe.mpr (hyeq ▸ hmy)
  have hxy₀ : x ≤ (y₀ : L) := sSup_le (by rintro _ ⟨m, hm, rfl⟩; exact hupper m hm)
  have hy₀x : (y₀ : L) ≤ x :=
    (le_sSup (Exterior.mem_toAmbientSet_iff.mpr ⟨y₀.2, hy₀⟩)).trans
      (by rw [← connAdjLeft_def]; exact hR.l_u_le x)
  exact ⟨x, (le_antisymm hxy₀ hy₀x) ▸ y₀.2, isLUB_sSup _⟩

/-- The join map `connAdjLeft C : Exterior ↥C → L` admits a right Galois adjoint if and only if `C`
is a connectivity in `L`. -/
theorem exists_galoisConnection_connAdjLeft_iff_isConnectivity {C : Set L} :
    (∃ R : L → Exterior ↥C, GaloisConnection (connAdjLeft C) R) ↔ IsConnectivity C :=
  exists_galoisConnection_connAdjLeft_iff_isSubchainmail.trans isConnectivity_iff.symm

end ComponentAPIAndAdjunction

/-! ### 2. Taxonomic Bridges and Unique Component Dominance -/

section TaxonomicBridgesAndOrthogonality
variable {L : Type*} [CompleteLattice L]

/-- Every typical connectivity in a complete lattice `L` is a connectivity in `L`. -/
theorem IsTypicalConnectivity.isConnectivity {C : Set L} (h : IsTypicalConnectivity C) :
    IsConnectivity C := by
  obtain ⟨hcl1, hnot0⟩ := isTypicalConnectivity_iff.mp h
  rw [isConnectivity_iff, isSubchainmail_iff_forall_isMail_exists]
  intro M hM
  obtain ⟨⟨m₀, hm₀⟩, q, hq⟩ := isMail_iff.mp hM
  have hq_ne : (q : L) ≠ ⊥ := fun hqbot ↦ hnot0 (isCl0_iff.mpr (hqbot ▸ q.2))
  have hsub : ((↑) '' M : Set L) ⊆ C := by rintro _ ⟨m, -, rfl⟩; exact m.2
  refine ⟨sSup ((↑) '' M : Set L), isCl1_iff.mp hcl1 hsub ⟨m₀.1, m₀, hm₀, rfl⟩
    ⟨q.1, hq_ne, by rintro _ ⟨m, hm, rfl⟩; exact hq m hm⟩, isLUB_sSup _⟩

/-- Every Serra connectivity in a complete lattice `L` is a connectivity in `L`. -/
theorem IsSerraConnectivity.isConnectivity {C : Set L} (h : IsSerraConnectivity C) :
    IsConnectivity C := (isSerraConnectivity_iff.mp h).1.isConnectivity

/-- A subset `C` of a complete lattice `L` is a connectivity if and only if for every `x : L`, every
connected element `c ∈ C` with `c ≤ x` lies below a unique `C`-component of `x`. -/
theorem isConnectivity_iff_forall_existsUnique_connComponents {C : Set L} :
    IsConnectivity C ↔ ∀ (x : L), ∀ c ∈ C, c ≤ x → ∃! m, m ∈ connComponents C x ∧ c ≤ m := by
  refine ⟨fun hC x c hc hcx ↦ hC.existsUnique_connComponents hc hcx, fun h ↦ ?_⟩
  rw [isConnectivity_iff, isSubchainmail_iff_forall_isMail_exists]
  intro M hM
  obtain ⟨⟨m₀, hm₀⟩, q, hq⟩ := isMail_iff.mp hM
  let x : L := sSup ((↑) '' M : Set L)
  have hqx : (q : L) ≤ x := (Subtype.coe_le_coe.mpr (hq m₀ hm₀)).trans (le_sSup ⟨m₀, hm₀, rfl⟩)
  obtain ⟨c₀, ⟨hc₀comp, hqc₀⟩, huniq⟩ := h x q.1 q.2 hqx
  have hupper : ∀ m ∈ M, (m : L) ≤ c₀ := fun m hm ↦ by
    obtain ⟨cm, ⟨hcm_comp, hmcm⟩, -⟩ := h x m.1 m.2 (le_sSup ⟨m, hm, rfl⟩)
    exact (huniq cm ⟨hcm_comp, (Subtype.coe_le_coe.mpr (hq m hm)).trans hmcm⟩) ▸ hmcm
  have hxc₀ : x ≤ c₀ := sSup_le (by rintro _ ⟨m, hm, rfl⟩; exact hupper m hm)
  exact ⟨x, (le_antisymm hxc₀ (connComponents_le hc₀comp)).symm ▸
    connComponents_subset C x hc₀comp, isLUB_sSup _⟩

end TaxonomicBridgesAndOrthogonality

/-! ### 3. Kernel Connectivities and Their Exteriors -/

section KernelConnectivities
variable {L : Type*} [CompleteLattice L]

private lemma sSup_mem_of_isConnectivity_of_bddBelow_mem {C S : Set L} (hC : IsConnectivity C)
    (hSC : S ⊆ C) (hne : S.Nonempty) {c : L} (hcC : c ∈ C) (hcS : ∀ x ∈ S, c ≤ x) :
    sSup S ∈ C := by
  obtain ⟨s₀, hs₀⟩ := hne
  let M : Set ↥C := Subtype.val ⁻¹' S
  have hM_mail : IsMail M := isMail_iff.mpr
    ⟨⟨⟨s₀, hSC hs₀⟩, hs₀⟩, ⟨c, hcC⟩, fun m hm ↦ hcS m.1 hm⟩
  obtain ⟨a, haC, ha⟩ :=
    isSubchainmail_iff_forall_isMail_exists.mp (isConnectivity_iff.mp hC) hM_mail
  have himg : ((↑) '' M : Set L) = S :=
    Set.ext fun y ↦ ⟨fun ⟨_, hy, hye⟩ ↦ hye ▸ hy, fun hy ↦ ⟨⟨y, hSC hy⟩, hy, rfl⟩⟩
  exact ((isLUB_sSup S).unique (himg ▸ ha)) ▸ haC

private lemma sSup_mem_of_isConnectivity_of_bot_mem {C : Set L} (hC : IsConnectivity C)
    (hbot : (⊥ : L) ∈ C) {S : Set L} (hSC : S ⊆ C) : sSup S ∈ C := by
  classical
  by_cases hne : S.Nonempty
  · exact sSup_mem_of_isConnectivity_of_bddBelow_mem hC hSC hne hbot fun _ _ ↦ bot_le
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]; exact hbot

private lemma connComponents_eq_singleton_sSup_of_forall_sSup_mem {C : Set L}
    (hsSup : ∀ S : Set L, S ⊆ C → sSup S ∈ C) (x : L) :
    connComponents C x = {sSup (C ∩ Set.Iic x)} := by
  let m : L := sSup (C ∩ Set.Iic x)
  have hmC : m ∈ C := hsSup (C ∩ Set.Iic x) Set.inter_subset_left
  have hmx : m ≤ x := sSup_le fun _ hy ↦ hy.2
  ext y; rw [mem_connComponents_iff, Set.mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ ⟨⟨hmC, hmx⟩, fun _ hz _ ↦ le_sSup ⟨hz.1, hz.2⟩⟩⟩
  exact le_antisymm (le_sSup ⟨hy.prop.1, hy.prop.2⟩)
    (hy.le_of_ge ⟨hmC, hmx⟩ (le_sSup ⟨hy.prop.1, hy.prop.2⟩))

/-- Five-way equivalence characterizing kernel connectivities `(L, C)` among connectivity lattices:
`(i)` `⊥ ∈ C`, `(ii)` closure of `C` under arbitrary joins in `L`,
`(iii)` `connComponents C x = {sSup (C ∩ Set.Iic x)}` for all `x`,
`(iv)` every `x : L` has a unique `C`-component, and
`(v)` every `x : L` has connected kernel `connKernel C x ∈ C`. -/
theorem isKernelConnectivity_tfae {C : Set L} (hC : IsConnectivity C) :
    List.TFAE
      [(⊥ : L) ∈ C,
       ∀ S : Set L, S ⊆ C → sSup S ∈ C,
       ∀ x : L, connComponents C x = {sSup (C ∩ Set.Iic x)},
       ∀ x : L, ∃! c : L, c ∈ connComponents C x,
       ∀ x : L, connKernel C x ∈ C] := by
  tfae_have 1 → 2 := fun hbot _ hSC ↦ sSup_mem_of_isConnectivity_of_bot_mem hC hbot hSC
  tfae_have 2 → 3 := connComponents_eq_singleton_sSup_of_forall_sSup_mem
  tfae_have 3 → 4 := fun h x ↦ by
    rw [h x]
    exact ⟨sSup (C ∩ Set.Iic x), Set.mem_singleton _, fun _ hy ↦ Set.mem_singleton_iff.mp hy⟩
  tfae_have 4 → 5 := fun h x ↦ by
    obtain ⟨c, hc, huniq⟩ := h x
    have heq : connComponents C x = {c} :=
      Set.ext fun y ↦ ⟨fun hy ↦ huniq y hy, fun hy ↦ (Set.mem_singleton_iff.mp hy) ▸ hc⟩
    rw [connKernel_def, heq, sSup_singleton]
    exact connComponents_subset C x hc
  tfae_have 5 → 1 := fun h ↦ by simpa [connKernel_bot] using h ⊥
  tfae_finish

/-- In a connectivity lattice `(L, C)`, `(CL0)` holds iff `C` is closed under arbitrary suprema in
`L`. -/
theorem IsConnectivity.isCl0_iff_forall_sSup_mem {C : Set L} (hC : IsConnectivity C) :
    IsCl0 C ↔ ∀ S : Set L, S ⊆ C → sSup S ∈ C :=
  isCl0_iff.trans ((isKernelConnectivity_tfae hC).out 1 2)

/-- In a connectivity lattice `(L, C)`, `(CL0)` holds iff
`connComponents C x = {sSup (C ∩ Set.Iic x)}` for every `x : L`. -/
theorem IsConnectivity.isCl0_iff_forall_connComponents_eq_singleton {C : Set L}
    (hC : IsConnectivity C) :
    IsCl0 C ↔ ∀ x : L, connComponents C x = {sSup (C ∩ Set.Iic x)} :=
  isCl0_iff.trans ((isKernelConnectivity_tfae hC).out 1 3)

/-- In a connectivity lattice `(L, C)`, `(CL0)` holds iff every `x : L` possesses a unique
`C`-component. -/
theorem IsConnectivity.isCl0_iff_forall_existsUnique_mem_connComponents {C : Set L}
    (hC : IsConnectivity C) :
    IsCl0 C ↔ ∀ x : L, ∃! c : L, c ∈ connComponents C x :=
  isCl0_iff.trans ((isKernelConnectivity_tfae hC).out 1 4)

/-- In a connectivity lattice `(L, C)`, `(CL0)` holds iff `connKernel C x ∈ C` for every `x : L`. -/
theorem IsConnectivity.isCl0_iff_forall_connKernel_mem {C : Set L} (hC : IsConnectivity C) :
    IsCl0 C ↔ ∀ x : L, connKernel C x ∈ C :=
  isCl0_iff.trans ((isKernelConnectivity_tfae hC).out 1 5)

/-- In a connectivity lattice `(L, C)`, `C` is a kernel connectivity iff `C` is closed under
arbitrary suprema in `L`. -/
theorem IsConnectivity.isKernelConnectivity_iff_forall_sSup_mem {C : Set L}
    (hC : IsConnectivity C) :
    IsKernelConnectivity C ↔ ∀ S : Set L, S ⊆ C → sSup S ∈ C :=
  (isKernelConnectivity_iff.trans (and_iff_right hC)).trans hC.isCl0_iff_forall_sSup_mem

/-- In a connectivity lattice `(L, C)`, `C` is a kernel connectivity iff
`connComponents C x = {sSup (C ∩ Set.Iic x)}` for every `x : L`. -/
theorem IsConnectivity.isKernelConnectivity_iff_forall_connComponents_eq_singleton {C : Set L}
    (hC : IsConnectivity C) :
    IsKernelConnectivity C ↔ ∀ x : L, connComponents C x = {sSup (C ∩ Set.Iic x)} :=
  (isKernelConnectivity_iff.trans (and_iff_right hC)).trans
    hC.isCl0_iff_forall_connComponents_eq_singleton

/-- In a connectivity lattice `(L, C)`, `C` is a kernel connectivity iff every `x : L` possesses a
unique `C`-component. -/
theorem IsConnectivity.isKernelConnectivity_iff_forall_existsUnique_mem_connComponents {C : Set L}
    (hC : IsConnectivity C) :
    IsKernelConnectivity C ↔ ∀ x : L, ∃! c : L, c ∈ connComponents C x :=
  (isKernelConnectivity_iff.trans (and_iff_right hC)).trans
    hC.isCl0_iff_forall_existsUnique_mem_connComponents

/-- In a connectivity lattice `(L, C)`, `C` is a kernel connectivity iff `connKernel C x ∈ C` for
every `x : L`. -/
theorem IsConnectivity.isKernelConnectivity_iff_forall_connKernel_mem {C : Set L}
    (hC : IsConnectivity C) :
    IsKernelConnectivity C ↔ ∀ x : L, connKernel C x ∈ C :=
  (isKernelConnectivity_iff.trans (and_iff_right hC)).trans hC.isCl0_iff_forall_connKernel_mem

/-- Unconditional characterization of kernel connectivities: a subset `C` of a complete lattice `L`
is a kernel connectivity if and only if `C` is closed under arbitrary suprema in `L`. -/
theorem isKernelConnectivity_iff_forall_sSup_mem {C : Set L} :
    IsKernelConnectivity C ↔ ∀ S : Set L, S ⊆ C → sSup S ∈ C := by
  rw [isKernelConnectivity_iff]
  refine ⟨fun ⟨hC, h0⟩ ↦ hC.isCl0_iff_forall_sSup_mem.mp h0, fun hsSup ↦ ?_⟩
  refine ⟨isConnectivity_iff.mpr (isSubchainmail_iff.mpr fun M _ ↦
    ⟨sSup ((↑) '' M : Set L), hsSup _ ?_, isLUB_sSup _⟩),
    isCl0_iff.mpr (by rw [← sSup_empty]; exact hsSup ∅ (Set.empty_subset C))⟩
  rintro _ ⟨m, -, rfl⟩
  exact m.2

/-- Every kernel connectivity `C` in `L` is closed under arbitrary suprema in `L`. -/
theorem IsKernelConnectivity.sSup_mem {C : Set L} (hK : IsKernelConnectivity C) {S : Set L}
    (hSC : S ⊆ C) : sSup S ∈ C :=
  isKernelConnectivity_iff_forall_sSup_mem.mp hK S hSC

/-- In a kernel connectivity lattice `(L, C)`, `connComponents C x = {sSup (C ∩ Set.Iic x)}`. -/
theorem IsKernelConnectivity.connComponents_eq_singleton {C : Set L} (hK : IsKernelConnectivity C)
    (x : L) : connComponents C x = {sSup (C ∩ Set.Iic x)} :=
  (isKernelConnectivity_iff.mp hK).1.isCl0_iff_forall_connComponents_eq_singleton.mp
    (isKernelConnectivity_iff.mp hK).2 x

/-- In a kernel connectivity lattice `(L, C)`, `connKernel C x = sSup (C ∩ Set.Iic x)`. -/
theorem IsKernelConnectivity.connKernel_eq_sSup {C : Set L} (hK : IsKernelConnectivity C) (x : L) :
    connKernel C x = sSup (C ∩ Set.Iic x) := by
  rw [connKernel_def, hK.connComponents_eq_singleton x, sSup_singleton]

/-- In a kernel connectivity lattice `(L, C)`, every kernel `connKernel C x` belongs to `C`. -/
theorem IsKernelConnectivity.connKernel_mem {C : Set L} (hK : IsKernelConnectivity C) (x : L) :
    connKernel C x ∈ C :=
  (isKernelConnectivity_iff.mp hK).1.isCl0_iff_forall_connKernel_mem.mp
    (isKernelConnectivity_iff.mp hK).2 x

/-- In a kernel connectivity lattice `(L, C)`, every element of `Exterior ↥C` is either `⊥` (`∅`) or
a singleton `Exterior.singleton c`. -/
theorem IsKernelConnectivity.eq_bot_or_exists_singleton {C : Set L} (hK : IsKernelConnectivity C)
    (D : Exterior ↥C) : D = ⊥ ∨ ∃ c : ↥C, D = Exterior.singleton c := by
  classical
  have hbot : (⊥ : L) ∈ C := isCl0_iff.mp (isKernelConnectivity_iff.mp hK).2
  by_cases hne : (D : Set ↥C).Nonempty
  · obtain ⟨c, hc⟩ := hne
    refine Or.inr ⟨c, SetLike.ext fun d ↦ ?_⟩
    rw [Exterior.mem_singleton_iff]
    exact ⟨fun hd ↦ D.isTotallyMailDisconnected hd hc ⟨⟨⊥, hbot⟩, bot_le, bot_le⟩,
      fun hd ↦ hd ▸ hc⟩
  · exact Or.inl (SetLike.ext fun d ↦
      ⟨fun hd ↦ False.elim (hne ⟨d, hd⟩), fun hd ↦ False.elim (Exterior.notMem_bot d hd)⟩)

/-- In a kernel connectivity lattice `(L, C)`, the ambient subsets of `L` arising from `Exterior ↥C`
are precisely the singletons `{x}` with `x ∈ C` together with `∅`. -/
theorem IsKernelConnectivity.setOf_exists_toAmbientSet_eq {C : Set L}
    (hK : IsKernelConnectivity C) :
    {S : Set L | ∃ D : Exterior ↥C, D.toAmbientSet = S} =
      ((fun x ↦ ({x} : Set L)) '' C) ∪ {∅} := by
  ext S
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Set.mem_singleton_iff]
  refine ⟨fun ⟨D, hD⟩ ↦ ?_, ?_⟩
  · subst hD
    rcases hK.eq_bot_or_exists_singleton D with rfl | ⟨c, rfl⟩
    · exact Or.inr (Exterior.toAmbientSet_bot C)
    · exact Or.inl ⟨c.1, c.2, (Exterior.toAmbientSet_singleton c).symm⟩
  · rintro (⟨x, hxC, rfl⟩ | rfl)
    · exact ⟨Exterior.singleton ⟨x, hxC⟩, Exterior.toAmbientSet_singleton ⟨x, hxC⟩⟩
    · exact ⟨⊥, Exterior.toAmbientSet_bot C⟩

end KernelConnectivities

/-! ### 4. `(CL1)` Characterization in Connectivity Lattices -/

section Cl1Characterization
variable {L : Type*} [CompleteLattice L]

/-- For any subset `C : Set L` satisfying `(CL1)`, `connComponents C x \ {⊥}` is totally
mail-disconnected in `{y : L | y ≠ ⊥}` for every `x : L`. -/
theorem IsCl1.isTotallyMailDisconnectedIn_connComponents_diff_bot {C : Set L} (h : IsCl1 C)
    (x : L) : IsTotallyMailDisconnectedIn {y : L | y ≠ ⊥} (connComponents C x \ {⊥}) := by
  refine isTotallyMailDisconnectedIn_iff.mpr ⟨fun _ hy ↦ hy.2, ?_⟩
  intro m₁ hm₁ m₂ hm₂ ⟨q, hq_ne, hqm₁, hqm₂⟩
  have hsub : ({m₁, m₂} : Set L) ⊆ C :=
    Set.pair_subset (connComponents_subset C x hm₁.1) (connComponents_subset C x hm₂.1)
  have hqb : ∀ z ∈ ({m₁, m₂} : Set L), q ≤ z := by
    rintro _ (rfl | rfl)
    exacts [hqm₁, hqm₂]
  have hsC : sSup ({m₁, m₂} : Set L) ∈ C :=
    isCl1_iff.mp h hsub ⟨m₁, Or.inl rfl⟩ ⟨q, hq_ne, hqb⟩
  have hsx : sSup ({m₁, m₂} : Set L) ≤ x := by
    refine sSup_le ?_
    rintro _ (rfl | rfl)
    exacts [connComponents_le hm₁.1, connComponents_le hm₂.1]
  have hm₁s : m₁ = sSup ({m₁, m₂} : Set L) := le_antisymm (le_sSup (Or.inl rfl))
    ((mem_connComponents_iff.mp hm₁.1).le_of_ge ⟨hsC, hsx⟩ (le_sSup (Or.inl rfl)))
  have hm₂s : m₂ = sSup ({m₁, m₂} : Set L) := le_antisymm (le_sSup (Or.inr rfl))
    ((mem_connComponents_iff.mp hm₂.1).le_of_ge ⟨hsC, hsx⟩ (le_sSup (Or.inr rfl)))
  exact hm₁s.trans hm₂s.symm

/-- In a connectivity lattice `(L, C)`, `(CL1)` holds if and only if `connComponents C x \ {⊥}` is
totally mail-disconnected in `{y : L | y ≠ ⊥}` for every `x : L`. -/
theorem IsConnectivity.isCl1_iff_forall_connComponents_diff_bot {C : Set L}
    (hC : IsConnectivity C) :
    IsCl1 C ↔ ∀ x : L, IsTotallyMailDisconnectedIn {y : L | y ≠ ⊥} (connComponents C x \ {⊥}) := by
  refine ⟨fun h x ↦ h.isTotallyMailDisconnectedIn_connComponents_diff_bot x, fun hdisc ↦ ?_⟩
  rw [isCl1_iff]
  intro X hXC ⟨x₀, hx₀⟩ ⟨b, hb_ne, hbX⟩
  let x : L := sSup X
  obtain ⟨m₀, ⟨hm₀comp, hx₀m₀⟩, -⟩ := hC.existsUnique_connComponents (hXC hx₀) (le_sSup hx₀)
  have hm₀_ne : m₀ ≠ ⊥ := fun hm₀bot ↦ hb_ne (le_bot_iff.mp ((hbX x₀ hx₀).trans (hm₀bot ▸ hx₀m₀)))
  have hupper : ∀ z ∈ X, z ≤ m₀ := fun z hz ↦ by
    obtain ⟨mz, ⟨hmz_comp, hzmz⟩, -⟩ := hC.existsUnique_connComponents (hXC hz) (le_sSup hz)
    have hmz_ne : mz ≠ ⊥ := fun hmzbot ↦ hb_ne (le_bot_iff.mp ((hbX z hz).trans (hmzbot ▸ hzmz)))
    have hmzeq : mz = m₀ := (isTotallyMailDisconnectedIn_iff.mp (hdisc x)).2
      ⟨hmz_comp, hmz_ne⟩ ⟨hm₀comp, hm₀_ne⟩
      ⟨b, hb_ne, (hbX z hz).trans hzmz, (hbX x₀ hx₀).trans hx₀m₀⟩
    exact hmzeq ▸ hzmz
  have hxm₀ : sSup X = m₀ := le_antisymm (sSup_le hupper) (connComponents_le hm₀comp)
  rw [hxm₀]
  exact connComponents_subset C x hm₀comp

/-- In a connectivity lattice `(L, C)`, `(CL0)` implies `(CL1)`. -/
theorem IsConnectivity.isCl1_of_isCl0 {C : Set L} (hC : IsConnectivity C) (h0 : IsCl0 C) :
    IsCl1 C :=
  isCl1_iff.mpr fun _ hXC _ _ ↦ hC.isCl0_iff_forall_sSup_mem.mp h0 _ hXC

/-- Every kernel connectivity satisfies `(CL1)`. -/
theorem IsKernelConnectivity.isCl1 {C : Set L} (hK : IsKernelConnectivity C) : IsCl1 C :=
  (isKernelConnectivity_iff.mp hK).1.isCl1_of_isCl0 (isKernelConnectivity_iff.mp hK).2

end Cl1Characterization

/-! ### 5. Saturated, Well-Founded, Degenerate, Separated, and Absolute Connectivities -/

section SaturatedWellFoundedSeparatedAbsolute
variable {L : Type*} [CompleteLattice L]

/-- In a connectivity lattice `(L, C)`, `(CL2)` holds if and only if every `x : L` equals its own
`C`-kernel `connKernel C x`. -/
theorem IsConnectivity.isCl2_iff_forall_connKernel_eq {C : Set L} (hC : IsConnectivity C) :
    IsCl2 C ↔ ∀ x : L, connKernel C x = x := by
  refine ⟨fun h2 x ↦ le_antisymm (connKernel_le C x) ?_, fun hkern ↦
    isCl2_iff.mpr fun a ↦ ⟨connComponents C a, connComponents_subset C a, (hkern a).symm⟩⟩
  obtain ⟨X, hXC, rfl⟩ := isCl2_iff.mp h2 x
  refine sSup_le fun c hcX ↦ ?_
  obtain ⟨m, ⟨hm, hcm⟩, -⟩ := hC.existsUnique_connComponents (hXC hcX) (le_sSup hcX)
  exact hcm.trans (by rw [connKernel_def]; exact le_sSup hm)

/-- A connectivity `C` in `L` is saturated if and only if `connKernel C x = x` for every `x : L`. -/
theorem isSaturatedConnectivity_iff_forall_connKernel_eq {C : Set L} (hC : IsConnectivity C) :
    IsSaturatedConnectivity C ↔ ∀ x : L, connKernel C x = x := by
  rw [isSaturatedConnectivity_iff, and_iff_right hC, hC.isCl2_iff_forall_connKernel_eq]

/-- In a connectivity lattice `(L, C)`, `(CL2)` holds if and only if `connAdjRight hC` is a right
inverse of `connAdjLeft C`. -/
theorem IsConnectivity.isCl2_iff_rightInverse_connAdjRight {C : Set L} (hC : IsConnectivity C) :
    IsCl2 C ↔ Function.RightInverse (connAdjRight hC) (connAdjLeft C) := by
  rw [hC.isCl2_iff_forall_connKernel_eq]
  exact forall_congr' fun x ↦ by rw [connAdjLeft_connAdjRight]

/-- Condition `(CL0)` implies the well-foundedness density condition `(CL1½)`. -/
theorem IsCl0.isCl1Half {C : Set L} (h : IsCl0 C) : IsCl1Half C :=
  isCl1Half_iff.mpr fun _ _ ↦ ⟨⊥, isCl0_iff.mp h, bot_le⟩

/-- Condition `(CL2)` implies the well-foundedness density condition `(CL1½)`. -/
theorem IsCl2.isCl1Half {C : Set L} (h : IsCl2 C) : IsCl1Half C := by
  rw [isCl1Half_iff]
  intro a ha
  obtain ⟨X, hXC, rfl⟩ := isCl2_iff.mp h a
  have hne : X.Nonempty := by
    by_contra hemp
    exact ha ((Set.not_nonempty_iff_eq_empty.mp hemp) ▸ sSup_empty)
  obtain ⟨c, hcX⟩ := hne
  exact ⟨c, hXC hcX, le_sSup hcX⟩

/-- In a connectivity lattice `(L, C)`, `(CL1½)` implies `(CL1)`. -/
theorem IsConnectivity.isCl1_of_isCl1Half {C : Set L} (hC : IsConnectivity C) (h15 : IsCl1Half C) :
    IsCl1 C := by
  rw [isCl1_iff]
  intro X hXC hne ⟨b, hb_ne, hbX⟩
  obtain ⟨c, hcC, hcb⟩ := isCl1Half_iff.mp h15 hb_ne
  exact sSup_mem_of_isConnectivity_of_bddBelow_mem hC hXC hne hcC fun x hx ↦ hcb.trans (hbX x hx)

/-- Every well-founded connectivity satisfies `(CL1)`. -/
theorem IsWellFoundedConnectivity.isCl1 {C : Set L} (h : IsWellFoundedConnectivity C) : IsCl1 C :=
  (isWellFoundedConnectivity_iff.mp h).1.isCl1_of_isCl1Half (isWellFoundedConnectivity_iff.mp h).2

/-- Every kernel connectivity is a well-founded connectivity. -/
theorem IsKernelConnectivity.isWellFoundedConnectivity {C : Set L} (h : IsKernelConnectivity C) :
    IsWellFoundedConnectivity C :=
  isWellFoundedConnectivity_iff.mpr
    ⟨(isKernelConnectivity_iff.mp h).1, (isKernelConnectivity_iff.mp h).2.isCl1Half⟩

/-- Every saturated connectivity is a well-founded connectivity. -/
theorem IsSaturatedConnectivity.isWellFoundedConnectivity {C : Set L}
    (h : IsSaturatedConnectivity C) : IsWellFoundedConnectivity C :=
  isWellFoundedConnectivity_iff.mpr
    ⟨(isSaturatedConnectivity_iff.mp h).1, (isSaturatedConnectivity_iff.mp h).2.isCl1Half⟩

/-- Every saturated connectivity satisfies `(CL1)`. -/
theorem IsSaturatedConnectivity.isCl1 {C : Set L} (h : IsSaturatedConnectivity C) : IsCl1 C :=
  h.isWellFoundedConnectivity.isCl1

/-- A subset `C` of a complete lattice `L` equals `Set.univ` if and only if `C` is a connectivity
satisfying both `(CL0)` and `(CL2)`. -/
theorem eq_univ_iff_isConnectivity_and_isCl0_and_isCl2 {C : Set L} :
    C = Set.univ ↔ IsConnectivity C ∧ IsCl0 C ∧ IsCl2 C := by
  refine ⟨?_, fun ⟨hC, h0, h2⟩ ↦ Set.eq_univ_of_forall fun x ↦ ?_⟩
  · rintro rfl
    exact ⟨isConnectivity_iff.mpr isSubchainmail_univ, isCl0_iff.mpr (Set.mem_univ ⊥),
      isCl2_iff.mpr fun a ↦ ⟨{a}, Set.subset_univ _, sSup_singleton.symm⟩⟩
  · rw [← hC.isCl2_iff_forall_connKernel_eq.mp h2 x]
    exact hC.isCl0_iff_forall_connKernel_mem.mp h0 x

/-- A subset `C` of a complete lattice `L` is the degenerate connectivity (`C = Set.univ`) if and
only if `C` is a connectivity satisfying `(CL0)` and `(CL2)`. -/
theorem isDegenerateConnectivity_iff_isConnectivity_and_isCl0_and_isCl2 {C : Set L} :
    IsDegenerateConnectivity C ↔ IsConnectivity C ∧ IsCl0 C ∧ IsCl2 C :=
  isDegenerateConnectivity_iff.trans eq_univ_iff_isConnectivity_and_isCl0_and_isCl2

/-- In a connectivity lattice `(L, C)`, `C` is the degenerate connectivity iff `(CL0)` and `(CL2)`
both hold. -/
theorem IsConnectivity.isDegenerateConnectivity_iff {C : Set L} (hC : IsConnectivity C) :
    IsDegenerateConnectivity C ↔ IsCl0 C ∧ IsCl2 C := by
  rw [isDegenerateConnectivity_iff_isConnectivity_and_isCl0_and_isCl2, and_iff_right hC]

/-- A well-founded connectivity is a typical connectivity if and only if it is not a kernel
connectivity. -/
theorem IsWellFoundedConnectivity.isTypicalConnectivity_iff_not_isKernelConnectivity {C : Set L}
    (h : IsWellFoundedConnectivity C) : IsTypicalConnectivity C ↔ ¬ IsKernelConnectivity C := by
  have hC : IsConnectivity C := (isWellFoundedConnectivity_iff.mp h).1
  rw [isTypicalConnectivity_iff, isKernelConnectivity_iff, and_iff_right h.isCl1,
    and_iff_right hC]

/-- A connectivity `C` in `L` is a Serra connectivity if and only if it is not a kernel connectivity
and is a saturated connectivity. -/
theorem IsConnectivity.isSerraConnectivity_iff {C : Set L} (hC : IsConnectivity C) :
    IsSerraConnectivity C ↔ ¬ IsKernelConnectivity C ∧ IsSaturatedConnectivity C := by
  refine ⟨fun hs ↦ ?_, fun ⟨hnotK, hsat⟩ ↦ ?_⟩
  · obtain ⟨htyp, h2⟩ := Papers.arxiv_2501_19226.isSerraConnectivity_iff.mp hs
    exact ⟨fun hK ↦ (isTypicalConnectivity_iff.mp htyp).2 (isKernelConnectivity_iff.mp hK).2,
      isSaturatedConnectivity_iff.mpr ⟨hC, h2⟩⟩
  · exact Papers.arxiv_2501_19226.isSerraConnectivity_iff.mpr
      ⟨hsat.isWellFoundedConnectivity.isTypicalConnectivity_iff_not_isKernelConnectivity.mpr hnotK,
        (isSaturatedConnectivity_iff.mp hsat).2⟩

/-- A subset `C` of a complete lattice `L` is a Serra connectivity if and only if `C` is not a
kernel connectivity and `C` is a saturated connectivity. -/
theorem isSerraConnectivity_iff_not_isKernelConnectivity_and_isSaturatedConnectivity {C : Set L} :
    IsSerraConnectivity C ↔ ¬ IsKernelConnectivity C ∧ IsSaturatedConnectivity C :=
  ⟨fun hs ↦ hs.isConnectivity.isSerraConnectivity_iff.mp hs,
    fun ⟨hnotK, hsat⟩ ↦ (isSaturatedConnectivity_iff.mp hsat).1.isSerraConnectivity_iff.mpr
      ⟨hnotK, hsat⟩⟩

/-- In a connectivity lattice `(L, C)`, `(CL3)` holds if and only if `connAdjRight hC` is a left
inverse of `connAdjLeft C`. -/
theorem isCl3_iff_leftInverse_connAdjRight {C : Set L} (hC : IsConnectivity C) :
    IsCl3 C ↔ Function.LeftInverse (connAdjRight hC) (connAdjLeft C) := by
  rw [isCl3_iff]
  refine forall_congr' fun D ↦ ?_
  rw [← Exterior.toAmbientSet_inj, toAmbientSet_connAdjRight, eq_comm]

/-- Condition `(CL3)` is incompatible with `(CL0)`, because `(⊥ : Exterior ↥C)` has empty ambient
set whereas `connComponents C ⊥ = {⊥}` whenever `⊥ ∈ C`. -/
theorem IsCl3.not_isCl0 {C : Set L} (h : IsCl3 C) : ¬ IsCl0 C := by
  intro h0
  have hbot := isCl3_iff.mp h ⊥
  rw [Exterior.toAmbientSet_bot, connAdjLeft_bot, connComponents_bot_of_mem (isCl0_iff.mp h0)]
    at hbot
  exact Set.singleton_ne_empty ⊥ hbot.symm

/-- A separated connectivity never satisfies `(CL0)`. -/
theorem IsSeparatedConnectivity.not_isCl0 {C : Set L} (h : IsSeparatedConnectivity C) :
    ¬ IsCl0 C :=
  (isSeparatedConnectivity_iff.mp h).2.not_isCl0

/-- A separated connectivity lattice is never a kernel connectivity lattice. -/
theorem IsSeparatedConnectivity.not_isKernelConnectivity {C : Set L}
    (h : IsSeparatedConnectivity C) : ¬ IsKernelConnectivity C :=
  fun hK ↦ h.not_isCl0 (isKernelConnectivity_iff.mp hK).2

/-- Every well-founded separated connectivity is a typical connectivity. -/
theorem IsSeparatedConnectivity.isTypicalConnectivity_of_isWellFoundedConnectivity {C : Set L}
    (hwf : IsWellFoundedConnectivity C) (hsep : IsSeparatedConnectivity C) :
    IsTypicalConnectivity C :=
  hwf.isTypicalConnectivity_iff_not_isKernelConnectivity.mpr hsep.not_isKernelConnectivity

/-- Every absolute connectivity in `L` is a connectivity in `L`. -/
theorem IsAbsoluteConnectivity.isConnectivity {C : Set L} (h : IsAbsoluteConnectivity C) :
    IsConnectivity C :=
  (isAbsoluteConnectivity_iff.mp h).1

private lemma eq_connAdjRight_of_orderIso {C : Set L} (hC : IsConnectivity C)
    (e : Exterior ↥C ≃o L) (he : ⇑e = connAdjLeft C) :
    ⇑e.symm = connAdjRight hC :=
  eq_connAdjRight_of_galoisConnection hC (he ▸ e.to_galoisConnection)

/-- In an absolute connectivity lattice `(L, C)`, `connAdjRight h.isConnectivity` is a left inverse
of `connAdjLeft C`. -/
theorem IsAbsoluteConnectivity.leftInverse_connAdjRight {C : Set L}
    (h : IsAbsoluteConnectivity C) :
    Function.LeftInverse (connAdjRight h.isConnectivity) (connAdjLeft C) := fun D ↦ by
  obtain ⟨_, e, he⟩ := isAbsoluteConnectivity_iff.mp h
  have hsymm := eq_connAdjRight_of_orderIso h.isConnectivity e he
  have h1 : connAdjLeft C D = e D := congrFun he.symm D
  have h2 : connAdjRight h.isConnectivity (e D) = e.symm (e D) := congrFun hsymm.symm (e D)
  exact (congrArg (connAdjRight h.isConnectivity) h1).trans (h2.trans (e.symm_apply_apply D))

/-- In an absolute connectivity lattice `(L, C)`, `connAdjRight h.isConnectivity` is a right inverse
of `connAdjLeft C`. -/
theorem IsAbsoluteConnectivity.rightInverse_connAdjRight {C : Set L}
    (h : IsAbsoluteConnectivity C) :
    Function.RightInverse (connAdjRight h.isConnectivity) (connAdjLeft C) := fun x ↦ by
  obtain ⟨_, e, he⟩ := isAbsoluteConnectivity_iff.mp h
  have hsymm := eq_connAdjRight_of_orderIso h.isConnectivity e he
  have h1 : connAdjRight h.isConnectivity x = e.symm x := congrFun hsymm.symm x
  have h2 : connAdjLeft C (e.symm x) = e (e.symm x) := congrFun he.symm (e.symm x)
  exact (congrArg (connAdjLeft C) h1).trans (h2.trans (e.apply_symm_apply x))

/-- Bundled connectivity order isomorphism `Exterior ↥C ≃o L` of an absolute connectivity lattice
`(L, C)`, with forward map `connAdjLeft C` and inverse map `connAdjRight h.isConnectivity`. -/
def IsAbsoluteConnectivity.connAdjOrderIso {C : Set L} (h : IsAbsoluteConnectivity C) :
    Exterior ↥C ≃o L where
  toFun := connAdjLeft C
  invFun := connAdjRight h.isConnectivity
  left_inv := h.leftInverse_connAdjRight
  right_inv := h.rightInverse_connAdjRight
  map_rel_iff' := by
    intro D₁ D₂
    change connAdjLeft C D₁ ≤ connAdjLeft C D₂ ↔ D₁ ≤ D₂
    obtain ⟨_, e, he⟩ := isAbsoluteConnectivity_iff.mp h
    rw [← he]
    exact e.map_rel_iff

lemma IsAbsoluteConnectivity.connAdjOrderIso_def {C : Set L} (h : IsAbsoluteConnectivity C) :
    (h.connAdjOrderIso : Exterior ↥C ≃ L) =
      ⟨connAdjLeft C, connAdjRight h.isConnectivity, h.leftInverse_connAdjRight,
        h.rightInverse_connAdjRight⟩ := rfl
@[simp] lemma IsAbsoluteConnectivity.coe_connAdjOrderIso {C : Set L}
    (h : IsAbsoluteConnectivity C) : ⇑h.connAdjOrderIso = connAdjLeft C := rfl
@[simp] lemma IsAbsoluteConnectivity.connAdjOrderIso_symm_apply {C : Set L}
    (h : IsAbsoluteConnectivity C) (x : L) :
    h.connAdjOrderIso.symm x = connAdjRight h.isConnectivity x := rfl

/-- A subset `C` of a complete lattice `L` is both a separated connectivity and a Serra connectivity
if and only if `C` is an absolute connectivity. -/
theorem isSeparatedConnectivity_and_isSerraConnectivity_iff_isAbsoluteConnectivity {C : Set L} :
    (IsSeparatedConnectivity C ∧ IsSerraConnectivity C) ↔ IsAbsoluteConnectivity C := by
  refine ⟨fun ⟨hsep, hserra⟩ ↦ ?_, fun habs ↦ ?_⟩
  · obtain ⟨hC, h3⟩ := isSeparatedConnectivity_iff.mp hsep
    have hleft : Function.LeftInverse (connAdjRight hC) (connAdjLeft C) :=
      (isCl3_iff_leftInverse_connAdjRight hC).mp h3
    have hright : Function.RightInverse (connAdjRight hC) (connAdjLeft C) :=
      hC.isCl2_iff_rightInverse_connAdjRight.mp (isSerraConnectivity_iff.mp hserra).2
    refine isAbsoluteConnectivity_iff.mpr ⟨hC, ⟨{
      toFun := connAdjLeft C
      invFun := connAdjRight hC
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := by
        intro D₁ D₂
        change connAdjLeft C D₁ ≤ connAdjLeft C D₂ ↔ D₁ ≤ D₂
        refine ⟨fun hle ↦ ?_, fun hle ↦ connAdjLeft_monotone C hle⟩
        have hgc := hC.galoisConnection.le_iff_le.mp hle
        rwa [hleft D₂] at hgc }, rfl⟩⟩
  · have hC : IsConnectivity C := habs.isConnectivity
    have h3 : IsCl3 C := (isCl3_iff_leftInverse_connAdjRight hC).mpr habs.leftInverse_connAdjRight
    have h2 : IsCl2 C :=
      hC.isCl2_iff_rightInverse_connAdjRight.mpr habs.rightInverse_connAdjRight
    have hsep : IsSeparatedConnectivity C := isSeparatedConnectivity_iff.mpr ⟨hC, h3⟩
    exact ⟨hsep, hC.isSerraConnectivity_iff.mpr
      ⟨hsep.not_isKernelConnectivity, isSaturatedConnectivity_iff.mpr ⟨hC, h2⟩⟩⟩

end SaturatedWellFoundedSeparatedAbsolute

/-! ### 6. Join-Closure `sigmaSpan C` (`Σ C`) and `(Σ C, C)` Equivalences -/

section SigmaSpan
variable {L : Type*} [CompleteLattice L]

/-- The join-closure `sigmaSpan C` is closed under arbitrary suprema in `L`. -/
theorem sSup_mem_sigmaSpan {C T : Set L} (hT : T ⊆ sigmaSpan C) : sSup T ∈ sigmaSpan C := by
  refine mem_sigmaSpan_iff.mpr ⟨{c : L | c ∈ C ∧ ∃ t ∈ T, c ≤ t}, fun _ hc ↦ hc.1,
    le_antisymm ?_ ?_⟩
  · refine sSup_le fun t htT ↦ ?_
    obtain ⟨St, hStC, rfl⟩ := mem_sigmaSpan_iff.mp (hT htT)
    exact sSup_le fun c hcSt ↦ le_sSup ⟨hStC hcSt, _, htT, le_sSup hcSt⟩
  · exact sSup_le fun _ ⟨_, _, htT, hct⟩ ↦ hct.trans (le_sSup htT)

/-- The join-closure `sigmaSpan C` is closed under binary joins in `L`. -/
theorem sup_mem_sigmaSpan {C : Set L} {x y : L} (hx : x ∈ sigmaSpan C) (hy : y ∈ sigmaSpan C) :
    x ⊔ y ∈ sigmaSpan C :=
  sSup_pair (a := x) (b := y) ▸ sSup_mem_sigmaSpan (Set.pair_subset hx hy)

/-- Idempotence of `sigmaSpan`: `sigmaSpan (sigmaSpan C) = sigmaSpan C`. -/
@[simp] theorem sigmaSpan_idem (C : Set L) : sigmaSpan (sigmaSpan C) = sigmaSpan C :=
  Set.Subset.antisymm (fun _ hx ↦ by
    obtain ⟨T, hT, rfl⟩ := mem_sigmaSpan_iff.mp hx
    exact sSup_mem_sigmaSpan hT) (subset_sigmaSpan _)

/-- Canonical `CompleteLattice` structure on the join-closure `↥(sigmaSpan C)` whose partial order
is induced from `L`, whose `⊥` has underlying value `⊥ : L`, and whose `sSup` and `⊔` are computed
directly in `L`. -/
noncomputable scoped instance instCompleteLatticeSigmaSpan (C : Set L) :
    CompleteLattice ↥(sigmaSpan C) where
  __ := @completeLatticeOfSup ↥(sigmaSpan C) inferInstance
    ⟨fun S ↦ ⟨sSup ((↑) '' S : Set L),
      sSup_mem_sigmaSpan (by rintro _ ⟨x, -, rfl⟩; exact x.2)⟩⟩
    (fun S ↦ ⟨fun x hx ↦ le_sSup ⟨x, hx, rfl⟩,
      fun b hb ↦ sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hb hx)⟩)
  sup a b := ⟨(a : L) ⊔ (b : L), sup_mem_sigmaSpan a.2 b.2⟩
  le_sup_left a b := le_sup_left (a := (a : L)) (b := (b : L))
  le_sup_right a b := le_sup_right (a := (a : L)) (b := (b : L))
  sup_le a b c := sup_le (a := (a : L)) (b := (b : L)) (c := (c : L))
  bot := ⟨⊥, bot_mem_sigmaSpan C⟩
  bot_le a := bot_le (a := (a : L))

@[simp] lemma instCompleteLatticeSigmaSpan_toPartialOrder (C : Set L) :
    (instCompleteLatticeSigmaSpan C).toPartialOrder =
      (inferInstance : PartialOrder ↥(sigmaSpan C)) := rfl
@[simp] lemma coe_bot_sigmaSpan (C : Set L) : ((⊥ : ↥(sigmaSpan C)) : L) = ⊥ := rfl
@[simp] lemma coe_sSup_sigmaSpan (C : Set L) (S : Set ↥(sigmaSpan C)) :
    ((sSup S : ↥(sigmaSpan C)) : L) = sSup ((↑) '' S : Set L) := rfl
@[simp] lemma coe_sup_sigmaSpan (C : Set L) (a b : ↥(sigmaSpan C)) :
    ((a ⊔ b : ↥(sigmaSpan C)) : L) = (a : L) ⊔ (b : L) := rfl

/-- The subset `C` viewed inside its join-closure `↥(sigmaSpan C)` via `Subtype.val ⁻¹' C`. -/
def sigmaSpanConn (C : Set L) : Set ↥(sigmaSpan C) := Subtype.val ⁻¹' C
lemma sigmaSpanConn_def (C : Set L) : sigmaSpanConn C = Subtype.val ⁻¹' C := rfl
@[simp, grind =] lemma mem_sigmaSpanConn_iff {C : Set L} {x : ↥(sigmaSpan C)} :
    x ∈ sigmaSpanConn C ↔ (x : L) ∈ C := Iff.rfl

/-- Canonical order isomorphism between `↥C` and `↥(sigmaSpanConn C)`. -/
def sigmaSpanConnOrderIso (C : Set L) : ↥C ≃o ↥(sigmaSpanConn C) where
  toFun c := ⟨⟨c.1, subset_sigmaSpan C c.2⟩, c.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl
@[simp] lemma coe_coe_sigmaSpanConnOrderIso (C : Set L) (c : ↥C) :
    (((sigmaSpanConnOrderIso C c : ↥(sigmaSpanConn C)) : ↥(sigmaSpan C)) : L) = (c : L) := rfl
@[simp] lemma coe_sigmaSpanConnOrderIso_symm (C : Set L) (x : ↥(sigmaSpanConn C)) :
    ((sigmaSpanConnOrderIso C).symm x : L) = ((x : ↥(sigmaSpan C)) : L) := rfl

/-- Membership in `connComponents (sigmaSpanConn C) x` coincides with membership of `(y : L)` in
`connComponents C (x : L)`. -/
lemma mem_connComponents_sigmaSpanConn_iff {C : Set L} {x y : ↥(sigmaSpan C)} :
    y ∈ connComponents (sigmaSpanConn C) x ↔ (y : L) ∈ connComponents C (x : L) := by
  rw [mem_connComponents_iff, mem_connComponents_iff]
  refine ⟨fun hy ↦ ⟨⟨mem_sigmaSpanConn_iff.mp hy.prop.1, hy.prop.2⟩,
      fun w ⟨hwC, hwx⟩ hyw ↦ hy.le_of_ge (y := ⟨w, subset_sigmaSpan C hwC⟩) ⟨hwC, hwx⟩ hyw⟩,
    fun hy ↦ ⟨⟨mem_sigmaSpanConn_iff.mpr hy.prop.1, hy.prop.2⟩,
      fun z ⟨hzC, hzx⟩ hyz ↦ hy.le_of_ge ⟨mem_sigmaSpanConn_iff.mp hzC, hzx⟩ hyz⟩⟩

private lemma isMail_image_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) {M : Set α} (hM : IsMail M) : IsMail (e '' M) := by
  obtain ⟨⟨m₀, hm₀⟩, q, hq⟩ := isMail_iff.mp hM
  refine isMail_iff.mpr ⟨⟨e m₀, m₀, hm₀, rfl⟩, e q, ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  exact e.monotone (hq m hm)

/-- `(L, C)` is a connectivity lattice if and only if `(↥(sigmaSpan C), sigmaSpanConn C)` is a
connectivity lattice. -/
theorem isConnectivity_iff_sigmaSpanConn {C : Set L} :
    IsConnectivity C ↔ IsConnectivity (sigmaSpanConn C) := by
  rw [isConnectivity_iff, isConnectivity_iff, isSubchainmail_iff_forall_isMail_exists,
    isSubchainmail_iff_forall_isMail_exists]
  let e := sigmaSpanConnOrderIso C
  refine ⟨fun h M' hM' ↦ ?_, fun h M hM ↦ ?_⟩
  · obtain ⟨a, haC, ha⟩ := h (isMail_image_orderIso e.symm hM')
    have himg : ((↑) '' (e.symm '' M') : Set L) =
        ((↑) '' ((↑) '' M' : Set ↥(sigmaSpan C)) : Set L) := by
      ext w; simp only [Set.mem_image]
      exact ⟨by rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩; exact ⟨m.1, ⟨m, hm, rfl⟩, rfl⟩,
        by rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩; exact ⟨e.symm m, ⟨m, hm, rfl⟩, rfl⟩⟩
    have ha_eq : a = sSup ((↑) '' ((↑) '' M' : Set ↥(sigmaSpan C)) : Set L) :=
      ha.unique (himg ▸ isLUB_sSup _)
    refine ⟨sSup ((↑) '' M' : Set ↥(sigmaSpan C)), ?_, isLUB_sSup _⟩
    rwa [mem_sigmaSpanConn_iff, coe_sSup_sigmaSpan, ← ha_eq]
  · obtain ⟨a, haC, ha⟩ := h (isMail_image_orderIso e hM)
    have ha_eq : a = sSup ((↑) '' (e '' M) : Set ↥(sigmaSpan C)) := ha.unique (isLUB_sSup _)
    have himg : ((↑) '' ((↑) '' (e '' M) : Set ↥(sigmaSpan C)) : Set L) = ((↑) '' M : Set L) := by
      ext w; simp only [Set.mem_image]
      exact ⟨by rintro ⟨_, ⟨_, ⟨m, hm, rfl⟩, rfl⟩, rfl⟩; exact ⟨m, hm, rfl⟩,
        by rintro ⟨m, hm, rfl⟩; exact ⟨(e m).1, ⟨e m, ⟨m, hm, rfl⟩, rfl⟩, rfl⟩⟩
    refine ⟨(a : L), mem_sigmaSpanConn_iff.mp haC, ?_⟩
    rw [ha_eq, coe_sSup_sigmaSpan, himg]
    exact isLUB_sSup _

private def exteriorMapSigmaSpanConn {C : Set L} (D : Exterior ↥C) :
    Exterior ↥(sigmaSpanConn C) where
  carrier := (sigmaSpanConnOrderIso C).symm ⁻¹' (D : Set ↥C)
  isTotallyMailDisconnected' := fun _ hx _ hy ⟨q, hqx, hqy⟩ ↦
    (sigmaSpanConnOrderIso C).symm.injective (D.isTotallyMailDisconnected hx hy
      ⟨(sigmaSpanConnOrderIso C).symm q, (sigmaSpanConnOrderIso C).symm.monotone hqx,
        (sigmaSpanConnOrderIso C).symm.monotone hqy⟩)

private def exteriorUnmapSigmaSpanConn {C : Set L} (E : Exterior ↥(sigmaSpanConn C)) :
    Exterior ↥C where
  carrier := sigmaSpanConnOrderIso C ⁻¹' (E : Set ↥(sigmaSpanConn C))
  isTotallyMailDisconnected' := fun _ hx _ hy ⟨q, hqx, hqy⟩ ↦
    (sigmaSpanConnOrderIso C).injective (E.isTotallyMailDisconnected hx hy
      ⟨sigmaSpanConnOrderIso C q, (sigmaSpanConnOrderIso C).monotone hqx,
        (sigmaSpanConnOrderIso C).monotone hqy⟩)

private lemma coe_connAdjLeft_exteriorMapSigmaSpanConn {C : Set L} (D : Exterior ↥C) :
    ((connAdjLeft (sigmaSpanConn C) (exteriorMapSigmaSpanConn D) : ↥(sigmaSpan C)) : L) =
      connAdjLeft C D := by
  rw [connAdjLeft_def, coe_sSup_sigmaSpan, connAdjLeft_def]
  congr 1
  ext w
  simp only [Set.mem_image, Exterior.mem_toAmbientSet_iff, mem_sigmaSpanConn_iff]
  constructor
  · rintro ⟨_, ⟨hwC, hwD⟩, rfl⟩
    exact ⟨hwC, hwD⟩
  · rintro ⟨hwC, hwD⟩
    exact ⟨⟨w, subset_sigmaSpan C hwC⟩, ⟨hwC, hwD⟩, rfl⟩

/-- Condition `(CL3)` holds for `C` in `L` if and only if `(CL3)` holds for `sigmaSpanConn C` in
`↥(sigmaSpan C)`. -/
theorem isCl3_iff_sigmaSpanConn {C : Set L} : IsCl3 C ↔ IsCl3 (sigmaSpanConn C) := by
  rw [isCl3_iff, isCl3_iff]
  refine ⟨fun h E ↦ ?_, fun h D ↦ ?_⟩
  · let D := exteriorUnmapSigmaSpanConn E
    have hED : exteriorMapSigmaSpanConn D = E := SetLike.ext fun _ ↦ Iff.rfl
    have hD := h D
    ext x
    rw [mem_connComponents_sigmaSpanConn_iff, ← hED,
      coe_connAdjLeft_exteriorMapSigmaSpanConn, ← hD, Exterior.mem_toAmbientSet_iff,
      Exterior.mem_toAmbientSet_iff]
    exact ⟨fun ⟨hxC, hxD⟩ ↦ ⟨mem_sigmaSpanConn_iff.mp hxC, hxD⟩,
      fun ⟨hxC, hxD⟩ ↦ ⟨mem_sigmaSpanConn_iff.mpr hxC, hxD⟩⟩
  · have hE := h (exteriorMapSigmaSpanConn D)
    ext w
    constructor
    · intro hw
      obtain ⟨hwC, hwD⟩ := Exterior.mem_toAmbientSet_iff.mp hw
      have hmem : (⟨w, subset_sigmaSpan C hwC⟩ : ↥(sigmaSpan C)) ∈
          (exteriorMapSigmaSpanConn D).toAmbientSet :=
        Exterior.mem_toAmbientSet_iff.mpr ⟨hwC, hwD⟩
      rw [hE, mem_connComponents_sigmaSpanConn_iff,
        coe_connAdjLeft_exteriorMapSigmaSpanConn] at hmem
      exact hmem
    · intro hw
      have hwC : w ∈ C := connComponents_subset C _ hw
      have hmem : (⟨w, subset_sigmaSpan C hwC⟩ : ↥(sigmaSpan C)) ∈
          connComponents (sigmaSpanConn C)
            (connAdjLeft (sigmaSpanConn C) (exteriorMapSigmaSpanConn D)) := by
        rwa [mem_connComponents_sigmaSpanConn_iff, coe_connAdjLeft_exteriorMapSigmaSpanConn]
      rw [← hE, Exterior.mem_toAmbientSet_iff] at hmem
      exact Exterior.mem_toAmbientSet_iff.mpr ⟨hwC, hmem.2⟩

/-- `(L, C)` is a separated connectivity lattice if and only if `(↥(sigmaSpan C), sigmaSpanConn C)`
is a separated connectivity lattice. -/
theorem isSeparatedConnectivity_iff_sigmaSpanConn {C : Set L} :
    IsSeparatedConnectivity C ↔ IsSeparatedConnectivity (sigmaSpanConn C) := by
  rw [isSeparatedConnectivity_iff, isSeparatedConnectivity_iff, isConnectivity_iff_sigmaSpanConn,
    isCl3_iff_sigmaSpanConn]

/-- Condition `(CL0)` holds for `sigmaSpanConn C` in `↥(sigmaSpan C)` if and only if `(CL0)` holds
for `C` in `L`. -/
@[grind =] lemma isCl0_sigmaSpanConn_iff {C : Set L} :
    IsCl0 (sigmaSpanConn C) ↔ IsCl0 C := by
  rw [isCl0_iff, mem_sigmaSpanConn_iff, coe_bot_sigmaSpan, isCl0_iff]

/-- `(L, C)` is a kernel connectivity lattice if and only if `(↥(sigmaSpan C), sigmaSpanConn C)` is
a kernel connectivity lattice. -/
theorem isKernelConnectivity_iff_sigmaSpanConn {C : Set L} :
    IsKernelConnectivity C ↔ IsKernelConnectivity (sigmaSpanConn C) := by
  rw [isKernelConnectivity_iff, isKernelConnectivity_iff, isConnectivity_iff_sigmaSpanConn,
    isCl0_sigmaSpanConn_iff]

/-- Whenever `C` is a kernel connectivity in `L`, its join-closure equals `C`
(`sigmaSpan C = C`). -/
theorem IsKernelConnectivity.sigmaSpan_eq_self {C : Set L} (hK : IsKernelConnectivity C) :
    sigmaSpan C = C := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (subset_sigmaSpan C)
  obtain ⟨S, hSC, rfl⟩ := mem_sigmaSpan_iff.mp hx
  exact hK.sSup_mem hSC

/-- Condition `(CL2)` always holds unconditionally for `(↥(sigmaSpan C), sigmaSpanConn C)` for every
subset `C : Set L`. -/
theorem isCl2_sigmaSpanConn (C : Set L) : IsCl2 (sigmaSpanConn C) := by
  rw [isCl2_iff]
  intro x
  obtain ⟨S, hSC, hxS⟩ := mem_sigmaSpan_iff.mp x.2
  refine ⟨Subtype.val ⁻¹' S, fun y hy ↦ mem_sigmaSpanConn_iff.mpr (hSC hy), Subtype.ext ?_⟩
  rw [hxS, coe_sSup_sigmaSpan]
  congr 1
  ext w
  exact ⟨fun hw ↦ ⟨⟨w, subset_sigmaSpan C (hSC hw)⟩, hw, rfl⟩,
    fun ⟨_, hy, hye⟩ ↦ hye ▸ hy⟩

/-- Condition `(CL1½)` always holds unconditionally for `(↥(sigmaSpan C), sigmaSpanConn C)` for
every subset `C : Set L`. -/
theorem isCl1Half_sigmaSpanConn (C : Set L) : IsCl1Half (sigmaSpanConn C) :=
  (isCl2_sigmaSpanConn C).isCl1Half

/-- Whenever `C` is a connectivity in `L`, `(CL1)` holds for `sigmaSpanConn C` in
`↥(sigmaSpan C)`. -/
theorem IsConnectivity.isCl1_sigmaSpanConn {C : Set L} (hC : IsConnectivity C) :
    IsCl1 (sigmaSpanConn C) :=
  (isConnectivity_iff_sigmaSpanConn.mp hC).isCl1_of_isCl1Half (isCl1Half_sigmaSpanConn C)

private lemma sSup_n3_n4_sixElemPreconnLattice :
    sSup ({.n3, .n4} : Set SixElemPreconnLattice) = .n5 := by
  refine IsLUB.sSup_eq ⟨?_, fun b hb ↦ ?_⟩
  · rintro x (rfl | rfl) <;> decide
  · have h3 : SixElemPreconnLattice.n3 ≤ b := hb (Or.inl rfl)
    have h4 : SixElemPreconnLattice.n4 ≤ b := hb (Or.inr rfl)
    cases b <;> revert h3 h4 <;> decide

/-- In `SixElemPreconnLattice`, the join-closure of `hollowSet = {.n2, .n3, .n4, .n6}` is the entire
lattice `Set.univ`. -/
theorem sigmaSpan_hollowSet : sigmaSpan SixElemPreconnLattice.hollowSet = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  cases x with
  | n1 => exact bot_mem_sigmaSpan _
  | n2 => exact subset_sigmaSpan _ (by simp)
  | n3 => exact subset_sigmaSpan _ (by simp)
  | n4 => exact subset_sigmaSpan _ (by simp)
  | n5 =>
    refine mem_sigmaSpan_iff.mpr ⟨{.n3, .n4}, ?_, sSup_n3_n4_sixElemPreconnLattice.symm⟩
    rintro y (rfl | rfl) <;> simp
  | n6 => exact subset_sigmaSpan _ (by simp)

/-- On `SixElemPreconnLattice.hollowSet`, `sigmaSpanConn hollowSet` fails `IsCl1`, since
`{.n3, .n4}` is bounded below by `.n2 ≠ ⊥` with supremum `.n5 ∉ hollowSet`. -/
theorem not_isCl1_sigmaSpanConn_hollowSet :
    ¬ IsCl1 (sigmaSpanConn SixElemPreconnLattice.hollowSet) := by
  intro h
  let a₃ : ↥(sigmaSpan SixElemPreconnLattice.hollowSet) := ⟨.n3, subset_sigmaSpan _ (by simp)⟩
  let a₄ : ↥(sigmaSpan SixElemPreconnLattice.hollowSet) := ⟨.n4, subset_sigmaSpan _ (by simp)⟩
  let b₂ : ↥(sigmaSpan SixElemPreconnLattice.hollowSet) := ⟨.n2, subset_sigmaSpan _ (by simp)⟩
  have hsub : ({a₃, a₄} : Set ↥(sigmaSpan SixElemPreconnLattice.hollowSet)) ⊆
      sigmaSpanConn SixElemPreconnLattice.hollowSet := by
    rintro z (rfl | rfl) <;> simp [a₃, a₄]
  have hb_ne : b₂ ≠ ⊥ := by
    intro hbot
    have hval : (b₂ : SixElemPreconnLattice) =
        ((⊥ : ↥(sigmaSpan SixElemPreconnLattice.hollowSet)) : SixElemPreconnLattice) :=
      congrArg Subtype.val hbot
    rw [coe_bot_sigmaSpan] at hval
    exact absurd hval (by decide)
  have hble : ∀ z ∈ ({a₃, a₄} : Set ↥(sigmaSpan SixElemPreconnLattice.hollowSet)), b₂ ≤ z := by
    rintro z (rfl | rfl)
    · exact show SixElemPreconnLattice.n2 ≤ .n3 by decide
    · exact show SixElemPreconnLattice.n2 ≤ .n4 by decide
  have hmem := isCl1_iff.mp h hsub ⟨a₃, Or.inl rfl⟩ ⟨b₂, hb_ne, hble⟩
  rw [mem_sigmaSpanConn_iff, coe_sSup_sigmaSpan] at hmem
  have himg :
      ((↑) '' ({a₃, a₄} : Set ↥(sigmaSpan SixElemPreconnLattice.hollowSet)) :
        Set SixElemPreconnLattice) = {.n3, .n4} := by
    ext y
    simp [a₃, a₄]
  rw [himg, sSup_n3_n4_sixElemPreconnLattice] at hmem
  exact absurd hmem (by simp)

/-- `(L, C)` is a connectivity lattice with `⊥ ∉ C` if and only if
`(↥(sigmaSpan C), sigmaSpanConn C)` is a Serra connectivity lattice. -/
theorem isConnectivity_and_bot_notMem_iff_isSerraConnectivity_sigmaSpanConn {C : Set L} :
    (IsConnectivity C ∧ (⊥ : L) ∉ C) ↔ IsSerraConnectivity (sigmaSpanConn C) := by
  refine ⟨fun ⟨hC, hbot⟩ ↦ isSerraConnectivity_iff.mpr
    ⟨isTypicalConnectivity_iff.mpr ⟨hC.isCl1_sigmaSpanConn, ?_⟩, isCl2_sigmaSpanConn C⟩,
    fun hs ↦ ⟨isConnectivity_iff_sigmaSpanConn.mpr hs.isConnectivity, ?_⟩⟩
  · rw [isCl0_sigmaSpanConn_iff, isCl0_iff]
    exact hbot
  · have hnot0 := (isTypicalConnectivity_iff.mp (isSerraConnectivity_iff.mp hs).1).2
    rwa [isCl0_sigmaSpanConn_iff, isCl0_iff] at hnot0

end SigmaSpan

end Papers.arxiv_2501_19226
