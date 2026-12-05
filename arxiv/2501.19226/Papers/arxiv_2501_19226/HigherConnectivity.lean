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

/-!
# Higher Poset Connectivity and Börger's Multicoreflectivity Theorem

Formalization of the poset specialization of R. Börger's categorical connectivity theory presented
in the concluding section ("Higher connectivity") of *What is connectivity?* by Jean F. Du Plessis,
Zurab Janelidze, and Bernardus A. Wessels (`arXiv:2501.19226`), inside
`namespace Papers.arxiv_2501_19226` under standard Lean axioms.

## Main declarations

- **Poset sinks, orthogonality, and complete-lattice bridges:**
  - `IsPosetSink.isSinkOrthogonal_iff`: when `(x, B)` is a sink, `c` is orthogonal to `(x, B)` iff
    `c ≤ x → ∃! b, b ∈ B ∧ c ≤ b`.
  - `eq_setOf_maximal_of_isPosetSink_of_forall_isSinkOrthogonal` and
    `eq_connComponents_of_isPosetSink_of_forall_isSinkOrthogonal`: any `C`-valued sink `(x, B)`
    orthogonal to every `c ∈ C` coincides with `{c | Maximal (fun y ↦ y ∈ C ∧ y ≤ x) c}` (and
    hence with `connComponents C x` on a complete lattice).
  - `isPosetSink_connComponents`, `isConnectivity_iff_forall_isSinkOrthogonal_connComponents`, and
    `isMulticoreflective_iff_isConnectivity`: on a complete lattice `L`, a subset `C : Set L` is a
    connectivity iff every `c ∈ C` is orthogonal to `(x, connComponents C x)` for all `x : L`, iff
    `C` is multicoreflective in `L`.
- **Local joins:**
  - `isLocalJoin_iff_forall_Iic`: `IsLocalJoin X x` iff `x ∈ upperBounds X` and `⟨x, hxy⟩` is a
    least upper bound of `X` in `Set.Iic y` for every `y ≥ x`.
  - `IsLocalJoin.unique_of_bddAbove`: any two local joins of `X` sharing a common upper bound in
    `P` are equal.
- **Börger's multicoreflectivity theorem for posets:**
  - `IsSinkOrthogonallyClosed` and `IsLocalJoinClosedConnected`: sink-orthogonality closure `(ii)`
    and closure under local joins of order-connected subsets `(iii)`.
  - `IsMulticoreflective.isSinkOrthogonallyClosed` and
    `IsSinkOrthogonallyClosed.isLocalJoinClosedConnected`: unconditional forward implications
    `(i) → (ii) → (iii)` on arbitrary partially ordered sets.
  - `sevenElemLocalJoinPoset_forall_bddAbove_exists_isLocalJoin`,
    `isSinkOrthogonallyClosed_sevenElemLocalJoinPoset_subC`,
    `isLocalJoinClosedConnected_sevenElemLocalJoinPoset_subC`,
    `not_isMulticoreflective_sevenElemLocalJoinPoset_subC`, and
    `exists_poset_has_localJoin_and_closed_not_multicoreflective`: finite poset counterexample
    showing that existence of *some* local join for each bounded-above connected subset does not
    yield `(ii) → (i)` or `(iii) → (i)`.
  - `HasConnectedMulticolimits`, `hasConnectedMulticolimits_iff_forall_Iic_isChainmail`,
    `IsLocalJoinClosedConnected.isMulticoreflective`, and `borger_poset_tfae`: sharp equivalence
    `(i) ↔ (ii) ↔ (iii)` under Börger's connected-multicolimit condition, together with
    intended-domain witnesses on complete lattices (`borger_completeLattice_tfae`) and on the
    topless finite poset `SevenElemChainmailᵒᵈ`
    (`hasConnectedMulticolimits_sevenElemChainmail_dual`).

## Source correspondence

From `main.tex` (Section 5, "Higher connectivity", lines 1057–1072):
- Lines 1060–1063 (sinks, orthogonality, and complete-lattice connectivities):
  `IsPosetSink.isSinkOrthogonal_iff`, `isPosetSink_connComponents`,
  `isConnectivity_iff_forall_isSinkOrthogonal_connComponents`,
  `isMulticoreflective_iff_isConnectivity`.
- Line 1064 (local joins in principal downsets and posets with a top element):
  `isLocalJoin_iff_forall_Iic`, `IsLocalJoin.unique_of_bddAbove`, `isLocalJoin_iff_isLUB` (in
  `Defs.lean`).
- Lines 1064–1071 (poset specialization of Börger 1989, Theorem 1.2):
  `IsSinkOrthogonallyClosed`, `IsLocalJoinClosedConnected`,
  `IsMulticoreflective.isSinkOrthogonallyClosed`,
  `IsSinkOrthogonallyClosed.isLocalJoinClosedConnected`,
  `exists_poset_has_localJoin_and_closed_not_multicoreflective`, `HasConnectedMulticolimits`,
  `hasConnectedMulticolimits_iff_forall_Iic_isChainmail`, `borger_poset_tfae`.

## Formalization Notes

In `main.tex` (Section 5, "Higher connectivity", lines 1064–1071):
- **Typographical substitutions in items `(ii)` and `(iii)` (lines 1068–1070):** Item `(ii)` writes
  $\mathcal{A}$ (the symbol for the subcategory in Börger 1989) in place of $\mathcal{C}$, and item
  `(iii)` writes "$P$ is closed under local joins of connected subsets" in place of "$\mathcal{C}$
  is closed under local joins of connected subsets". These are formalized for `C : Set P` via
  `IsSinkOrthogonallyClosed` and `IsLocalJoinClosedConnected`.
- **Statement discrepancy in the multicolimit hypothesis (line 1064):** Line 1064 states that `(i)`,
  `(ii)`, and `(iii)` become equivalent "when every connected subset $X$ of $P$ having an upper
  bound has a local join" (`∀ X, IsOrderConnected X → BddAbove X → ∃ x, IsLocalJoin X x`). In the
  seven-element poset `SevenElemLocalJoinPoset`, every nonempty bounded-above subset has a local
  join (`sevenElemLocalJoinPoset_forall_bddAbove_exists_isLocalJoin`), and the subset
  `SevenElemLocalJoinPoset.subC = {.p0, .a1, .a2, .x1}` satisfies both `(ii)` and `(iii)` while
  failing `(i)` (`exists_poset_has_localJoin_and_closed_not_multicoreflective`), because
  `X = {.p0, .a1, .a2}` has `.x1` as a maximal local join yet admits no local join below its upper
  bound `.py`. Specializing Börger (1989), Theorem 1.2 faithfully to posets requires connected
  *multicolimits*, i.e., a local join of `X` below *every* upper bound `y` of `X`
  (`HasConnectedMulticolimits P`, equivalently `∀ y : P, IsChainmail (Set.Iic y)`), under which
  `(i) ↔ (ii) ↔ (iii)` holds (`borger_poset_tfae`).
-/

@[expose] public section

namespace Papers.arxiv_2501_19226

/-! ### 1. Poset Sinks, Orthogonality, Multicoreflectivity, and Complete-Lattice Bridges -/

section PosetSinks
variable {P : Type*} [PartialOrder P]

/-- The empty set forms a poset sink under every apex `x : P`. -/
lemma isPosetSink_empty (x : P) : IsPosetSink x (∅ : Set P) := by
  rw [isPosetSink_iff]
  intro _ hb
  exact False.elim hb

/-- A singleton `{b}` forms a poset sink under `x` iff `b ≤ x`. -/
lemma isPosetSink_singleton_iff {x b : P} :
    IsPosetSink x ({b} : Set P) ↔ b ≤ x := by
  simp [isPosetSink_iff]

/-- Subset monotonicity of `IsPosetSink` in the sink family `B`. -/
lemma IsPosetSink.mono_set {x : P} {B₁ B₂ : Set P} (h : IsPosetSink x B₂) (hsub : B₁ ⊆ B₂) :
    IsPosetSink x B₁ :=
  isPosetSink_iff.mpr fun _ hb ↦ isPosetSink_iff.mp h (hsub hb)

/-- Upward monotonicity of `IsPosetSink` in the apex `x`. -/
lemma IsPosetSink.mono_right {x y : P} {B : Set P} (h : IsPosetSink x B) (hxy : x ≤ y) :
    IsPosetSink y B :=
  isPosetSink_iff.mpr fun _ hb ↦ (isPosetSink_iff.mp h hb).trans hxy

/-- When `(x, B)` is a sink in `P`, orthogonality of `c` to `(x, B)` reduces to the one-way
condition `c ≤ x → ∃! b, b ∈ B ∧ c ≤ b`, since any `b ∈ B` above `c` already lies below `x`. -/
theorem IsPosetSink.isSinkOrthogonal_iff {x : P} {B : Set P} (hB : IsPosetSink x B) {c : P} :
    IsSinkOrthogonal c x B ↔ (c ≤ x → ∃! b, b ∈ B ∧ c ≤ b) := by
  rw [_root_.Papers.arxiv_2501_19226.isSinkOrthogonal_iff]
  exact ⟨fun h ↦ h.mp, fun h ↦ ⟨h, fun ⟨b, ⟨hbB, hcb⟩, _⟩ ↦ hcb.trans (isPosetSink_iff.mp hB hbB)⟩⟩

@[simp, grind =] lemma isSinkOrthogonal_empty_iff {c x : P} :
    IsSinkOrthogonal c x (∅ : Set P) ↔ ¬ c ≤ x := by
  rw [isSinkOrthogonal_iff]
  simp

/-- Orthogonality of `c` to a singleton sink `(x, {b})` with `b ≤ x`. -/
lemma isSinkOrthogonal_singleton_iff {c x b : P} (hbx : b ≤ x) :
    IsSinkOrthogonal c x ({b} : Set P) ↔ (c ≤ x → c ≤ b) := by
  rw [(isPosetSink_singleton_iff.mpr hbx).isSinkOrthogonal_iff]
  refine ⟨fun h hcx ↦ ?_, fun h hcx ↦ ⟨b, ⟨rfl, h hcx⟩, fun _ ⟨hy, _⟩ ↦ hy⟩⟩
  obtain ⟨y, ⟨rfl, hcy⟩, -⟩ := h hcx
  exact hcy

/-- Any subset `B ⊆ C` forming a sink `(x, B)` to which every element of `C` is orthogonal must
equal the set of maximal elements of `{y ∈ C | y ≤ x}`. -/
theorem eq_setOf_maximal_of_isPosetSink_of_forall_isSinkOrthogonal {C B : Set P} {x : P}
    (hBC : B ⊆ C) (hB : IsPosetSink x B) (horth : ∀ c ∈ C, IsSinkOrthogonal c x B) :
    B = {c : P | Maximal (fun y ↦ y ∈ C ∧ y ≤ x) c} := by
  ext b
  refine ⟨fun hb ↦ ⟨⟨hBC hb, isPosetSink_iff.mp hB hb⟩, fun y ⟨hyC, hyx⟩ hby ↦ ?_⟩,
    fun (hb : Maximal (fun y ↦ y ∈ C ∧ y ≤ x) b) ↦ ?_⟩
  · obtain ⟨b', ⟨hb'B, hyb'⟩, -⟩ := (hB.isSinkOrthogonal_iff.mp (horth y hyC)) hyx
    obtain ⟨_, -, hb_uniq⟩ :=
      (hB.isSinkOrthogonal_iff.mp (horth b (hBC hb))) (isPosetSink_iff.mp hB hb)
    have hbb' : b' = b :=
      (hb_uniq b' ⟨hb'B, hby.trans hyb'⟩).trans (hb_uniq b ⟨hb, le_rfl⟩).symm
    exact hbb' ▸ hyb'
  · obtain ⟨b', ⟨hb'B, hbb'⟩, -⟩ := (hB.isSinkOrthogonal_iff.mp (horth b hb.prop.1)) hb.prop.2
    have hb'b : b' ≤ b := hb.le_of_ge ⟨hBC hb'B, isPosetSink_iff.mp hB hb'B⟩ hbb'
    exact le_antisymm hbb' hb'b ▸ hb'B

/-- Uniqueness of the `C`-valued sink `(x, B)` orthogonal to every element of `C`. -/
theorem eq_of_isPosetSink_of_forall_isSinkOrthogonal {C B₁ B₂ : Set P} {x : P}
    (hB₁C : B₁ ⊆ C) (hB₁ : IsPosetSink x B₁) (horth₁ : ∀ c ∈ C, IsSinkOrthogonal c x B₁)
    (hB₂C : B₂ ⊆ C) (hB₂ : IsPosetSink x B₂) (horth₂ : ∀ c ∈ C, IsSinkOrthogonal c x B₂) :
    B₁ = B₂ :=
  (eq_setOf_maximal_of_isPosetSink_of_forall_isSinkOrthogonal hB₁C hB₁ horth₁).trans
    (eq_setOf_maximal_of_isPosetSink_of_forall_isSinkOrthogonal hB₂C hB₂ horth₂).symm

@[simp] lemma isMulticoreflective_empty : IsMulticoreflective (∅ : Set P) :=
  isMulticoreflective_iff.mpr fun x ↦
    ⟨∅, Set.Subset.rfl, isPosetSink_empty x, fun _ hc ↦ False.elim hc⟩

@[simp] lemma isMulticoreflective_univ : IsMulticoreflective (Set.univ : Set P) :=
  isMulticoreflective_iff.mpr fun x ↦
    ⟨{x}, Set.subset_univ _, isPosetSink_singleton_iff.mpr le_rfl,
      fun _ _ ↦ (isSinkOrthogonal_singleton_iff le_rfl).mpr id⟩

end PosetSinks

section CompleteLatticeSinks
variable {L : Type*} [CompleteLattice L]

/-- In a complete lattice `L`, any `C`-valued sink `(x, B)` orthogonal to every `c ∈ C` coincides
with `connComponents C x`. -/
theorem eq_connComponents_of_isPosetSink_of_forall_isSinkOrthogonal {C B : Set L} {x : L}
    (hBC : B ⊆ C) (hB : IsPosetSink x B) (horth : ∀ c ∈ C, IsSinkOrthogonal c x B) :
    B = connComponents C x := by
  rw [connComponents_def]
  exact eq_setOf_maximal_of_isPosetSink_of_forall_isSinkOrthogonal hBC hB horth

/-- For every subset `C : Set L` and `x : L`, `(x, connComponents C x)` is a poset sink. -/
theorem isPosetSink_connComponents (C : Set L) (x : L) : IsPosetSink x (connComponents C x) :=
  isPosetSink_iff.mpr fun _ hc ↦ connComponents_le hc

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

/-- A subset `C` of a complete lattice `L` is a connectivity iff every `c ∈ C` is orthogonal to
every component sink `(x, connComponents C x)`. -/
theorem isConnectivity_iff_forall_isSinkOrthogonal_connComponents {C : Set L} :
    IsConnectivity C ↔ ∀ (x : L), ∀ c ∈ C, IsSinkOrthogonal c x (connComponents C x) := by
  rw [isConnectivity_iff, isSubchainmail_iff]
  refine ⟨fun hC x c hc ↦ ?_, fun horth M hM ↦ ?_⟩
  · rw [(isPosetSink_connComponents C x).isSinkOrthogonal_iff]
    intro hcx
    let c₀ : ↥C := ⟨c, hc⟩
    let S : Set ↥C := {d : ↥C | (d : L) ≤ x}
    have hc₀S : c₀ ∈ S := hcx
    let M : Set ↥C := {d : ↥C | MailJoinedIn S c₀ d}
    have hc₀M : c₀ ∈ M := MailJoinedIn.refl hc₀S
    have hM_conn : IsMailConnected M :=
      isMailConnected_iff.mpr ⟨⟨c₀, hc₀M⟩, fun u hu v hv ↦
        (mailJoinedIn_component_self hc₀S hu).symm.trans (mailJoinedIn_component_self hc₀S hv)⟩
    obtain ⟨m, hmC, hm_lub⟩ := hC hM_conn
    have hcm : c ≤ m := hm_lub.1 ⟨c₀, hc₀M, rfl⟩
    have hmx : m ≤ x := by
      refine hm_lub.2 ?_
      rintro _ ⟨_, hdM, rfl⟩
      exact hdM.mem_right
    have hdom : ∀ y ∈ C, y ≤ x → c ≤ y → y ≤ m := fun y hyC hyx hcy ↦ by
      let y' : ↥C := ⟨y, hyC⟩
      have hy'M : y' ∈ M := mailJoinedIn_iff_reflTransGen.mpr
        ⟨hc₀S, hyx, Relation.ReflTransGen.single ⟨hc₀S, hyx, c₀, le_rfl, hcy⟩⟩
      exact hm_lub.1 ⟨y', hy'M, rfl⟩
    have hm_comp : m ∈ connComponents C x :=
      mem_connComponents_iff.mpr ⟨⟨hmC, hmx⟩, fun y ⟨hyC, hyx⟩ hmy ↦ hdom y hyC hyx (hcm.trans hmy)⟩
    refine ⟨m, ⟨hm_comp, hcm⟩, fun b' ⟨hb'comp, hcb'⟩ ↦ ?_⟩
    have hb' := mem_connComponents_iff.mp hb'comp
    have hb'm : b' ≤ m := hdom b' hb'.prop.1 hb'.prop.2 hcb'
    exact le_antisymm hb'm (hb'.le_of_ge ⟨hmC, hmx⟩ hb'm)
  · obtain ⟨⟨c₀, hc₀M⟩, hpath⟩ := isMailConnected_iff.mp hM
    let x : L := sSup ((↑) '' M : Set L)
    have hsink := isPosetSink_connComponents C x
    have hc₀x : (c₀ : L) ≤ x := le_sSup ⟨c₀, hc₀M, rfl⟩
    obtain ⟨b₀, ⟨hb₀comp, hc₀b₀⟩, -⟩ := (hsink.isSinkOrthogonal_iff.mp (horth x c₀.1 c₀.2)) hc₀x
    have hM_le : ∀ d ∈ M, (d : L) ≤ b₀ := fun d hdM ↦ by
      obtain ⟨-, -, hrt⟩ := mailJoinedIn_iff_reflTransGen.mp (hpath hc₀M hdM)
      induction hrt with
      | refl => exact hc₀b₀
      | @tail u v _ huv ih =>
        obtain ⟨huM, hvM, q, hqu, hqv⟩ := huv
        have hvx : (v : L) ≤ x := le_sSup ⟨v, hvM, rfl⟩
        obtain ⟨b₁, ⟨hb₁comp, hvb₁⟩, -⟩ := (hsink.isSinkOrthogonal_iff.mp (horth x v.1 v.2)) hvx
        have hqx : (q : L) ≤ x := (Subtype.coe_le_coe.mpr hqu).trans (le_sSup ⟨u, huM, rfl⟩)
        obtain ⟨_, -, hq_uniq⟩ := (hsink.isSinkOrthogonal_iff.mp (horth x q.1 q.2)) hqx
        have hb₁_eq : b₁ = b₀ :=
          (hq_uniq b₁ ⟨hb₁comp, (Subtype.coe_le_coe.mpr hqv).trans hvb₁⟩).trans
            (hq_uniq b₀ ⟨hb₀comp, (Subtype.coe_le_coe.mpr hqu).trans (ih huM)⟩).symm
        exact hb₁_eq ▸ hvb₁
    have hxb₀ : x ≤ b₀ := by
      refine sSup_le ?_
      rintro _ ⟨d, hdM, rfl⟩
      exact hM_le d hdM
    have hx_eq : x = b₀ := le_antisymm hxb₀ (connComponents_le hb₀comp)
    exact ⟨x, hx_eq.symm ▸ connComponents_subset C x hb₀comp, isLUB_sSup _⟩

/-- In a complete lattice `L`, a subset `C : Set L` is multicoreflective iff `C` is a
connectivity. -/
theorem isMulticoreflective_iff_isConnectivity {C : Set L} :
    IsMulticoreflective C ↔ IsConnectivity C := by
  rw [isMulticoreflective_iff, isConnectivity_iff_forall_isSinkOrthogonal_connComponents]
  refine ⟨fun h x ↦ ?_, fun h x ↦
    ⟨connComponents C x, connComponents_subset C x, isPosetSink_connComponents C x, h x⟩⟩
  obtain ⟨B, hBC, hBsink, horth⟩ := h x
  rwa [eq_connComponents_of_isPosetSink_of_forall_isSinkOrthogonal hBC hBsink horth] at horth

end CompleteLatticeSinks

/-! ### 2. Local Joins and Principal Downsets -/

section LocalJoins
variable {P : Type*} [PartialOrder P]

/-- Every local join of `X` is an upper bound of `X`. -/
lemma IsLocalJoin.mem_upperBounds {X : Set P} {x : P} (h : IsLocalJoin X x) :
    x ∈ upperBounds X :=
  fun _ hz ↦ (isLocalJoin_iff.mp h).1 hz

/-- Characterization of local joins via principal downsets: `x` is a local join of `X` iff
`x ∈ upperBounds X` and `⟨x, hxy⟩` is a least upper bound of `X` inside `Set.Iic y` for every
`y ≥ x`. -/
theorem isLocalJoin_iff_forall_Iic {X : Set P} {x : P} :
    IsLocalJoin X x ↔
      x ∈ upperBounds X ∧
        ∀ (y : P) (hxy : x ≤ y), IsLUB (Subtype.val ⁻¹' X : Set (Set.Iic y)) ⟨x, hxy⟩ := by
  rw [isLocalJoin_iff]
  refine ⟨fun ⟨hub, hmin⟩ ↦ ⟨fun _ hz ↦ hub hz, fun y hxy ↦
      ⟨fun _ hz ↦ hub hz, fun u hu ↦
        hmin hxy u.2 fun z hz ↦ @hu ⟨z, (hub hz).trans hxy⟩ hz⟩⟩,
    fun ⟨hub, hlub⟩ ↦ ⟨fun _ hz ↦ hub hz, fun y hxy u huy hu ↦
      @(hlub y hxy).2 ⟨u, huy⟩ fun _ hz ↦ hu hz⟩⟩

/-- Any two local joins of `X` bounded above by a common element `y : P` coincide. -/
theorem IsLocalJoin.unique_of_bddAbove {X : Set P} {x₁ x₂ y : P}
    (h₁ : IsLocalJoin X x₁) (h₂ : IsLocalJoin X x₂) (hy₁ : x₁ ≤ y) (hy₂ : x₂ ≤ y) :
    x₁ = x₂ :=
  le_antisymm
    ((isLocalJoin_iff.mp h₁).2 hy₁ hy₂ (isLocalJoin_iff.mp h₂).1)
    ((isLocalJoin_iff.mp h₂).2 hy₂ hy₁ (isLocalJoin_iff.mp h₁).1)

@[simp, grind =] lemma isLocalJoin_singleton_iff {a x : P} :
    IsLocalJoin ({a} : Set P) x ↔ x = a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ IsLUB.isLocalJoin isLUB_singleton⟩
  obtain ⟨hub, hmin⟩ := isLocalJoin_iff.mp h
  have hax : a ≤ x := hub (Set.mem_singleton a)
  exact le_antisymm (hmin le_rfl hax fun _ hz ↦ (Set.mem_singleton_iff.mp hz).le) hax

@[simp] lemma isLocalJoin_Iic_self (x : P) : IsLocalJoin (Set.Iic x) x :=
  IsLUB.isLocalJoin isLUB_Iic

end LocalJoins

/-! ### 3. Börger's Multicoreflectivity Theorem for Posets -/

section BorgerPredicates
variable {P : Type*} [PartialOrder P]

/-- Sink-orthogonality closure of `C : Set P` (condition `(ii)` in Börger's poset theorem): every
element `a : P` orthogonal to all sinks `(x, B)` to which every element of `C` is orthogonal belongs
to `C`. -/
def IsSinkOrthogonallyClosed (C : Set P) : Prop :=
  ∀ ⦃a : P⦄,
    (∀ (x : P) (B : Set P), IsPosetSink x B → (∀ c ∈ C, IsSinkOrthogonal c x B) →
      IsSinkOrthogonal a x B) →
    a ∈ C

lemma isSinkOrthogonallyClosed_def (C : Set P) :
    IsSinkOrthogonallyClosed C ↔
      ∀ ⦃a : P⦄,
        (∀ (x : P) (B : Set P), IsPosetSink x B → (∀ c ∈ C, IsSinkOrthogonal c x B) →
          IsSinkOrthogonal a x B) →
        a ∈ C := Iff.rfl

lemma isSinkOrthogonallyClosed_iff {C : Set P} :
    IsSinkOrthogonallyClosed C ↔
      ∀ ⦃a : P⦄,
        (∀ (x : P) (B : Set P), IsPosetSink x B → (∀ c ∈ C, IsSinkOrthogonal c x B) →
          IsSinkOrthogonal a x B) →
        a ∈ C := Iff.rfl

/-- Closure of `C : Set P` under local joins of order-connected subsets (condition `(iii)` in
Börger's poset theorem). -/
def IsLocalJoinClosedConnected (C : Set P) : Prop :=
  ∀ ⦃X : Set P⦄, X ⊆ C → IsOrderConnected X → ∀ ⦃x : P⦄, IsLocalJoin X x → x ∈ C

lemma isLocalJoinClosedConnected_def (C : Set P) :
    IsLocalJoinClosedConnected C ↔
      ∀ ⦃X : Set P⦄, X ⊆ C → IsOrderConnected X → ∀ ⦃x : P⦄, IsLocalJoin X x → x ∈ C := Iff.rfl

lemma isLocalJoinClosedConnected_iff {C : Set P} :
    IsLocalJoinClosedConnected C ↔
      ∀ ⦃X : Set P⦄, X ⊆ C → IsOrderConnected X → ∀ ⦃x : P⦄, IsLocalJoin X x → x ∈ C := Iff.rfl

/-- Unconditional implication `(i) → (ii)` on arbitrary posets: every multicoreflective subset is
sink-orthogonally closed. -/
theorem IsMulticoreflective.isSinkOrthogonallyClosed {C : Set P} (hC : IsMulticoreflective C) :
    IsSinkOrthogonallyClosed C := fun a ha ↦ by
  obtain ⟨B, hBC, hBsink, horth⟩ := isMulticoreflective_iff.mp hC a
  obtain ⟨b, ⟨hbB, hab⟩, -⟩ := (hBsink.isSinkOrthogonal_iff.mp (ha a B hBsink horth)) le_rfl
  exact le_antisymm hab (isPosetSink_iff.mp hBsink hbB) ▸ hBC hbB

/-- Unconditional implication `(ii) → (iii)` on arbitrary posets: every sink-orthogonally closed
subset is closed under local joins of order-connected subsets. -/
theorem IsSinkOrthogonallyClosed.isLocalJoinClosedConnected {C : Set P}
    (hC : IsSinkOrthogonallyClosed C) : IsLocalJoinClosedConnected C :=
  fun X hXC hXconn x₀ hx₀ ↦ hC fun y B hBsink horth ↦ by
    rw [hBsink.isSinkOrthogonal_iff]
    intro hx₀y
    obtain ⟨⟨z₀, hz₀X⟩, hjoined⟩ := isOrderConnected_iff.mp hXconn
    obtain ⟨hub_x₀, hmin_x₀⟩ := isLocalJoin_iff.mp hx₀
    have hz₀y : z₀ ≤ y := (hub_x₀ hz₀X).trans hx₀y
    obtain ⟨b₀, ⟨hb₀B, hz₀b₀⟩, hb₀_uniq⟩ :=
      (hBsink.isSinkOrthogonal_iff.mp (horth z₀ (hXC hz₀X))) hz₀y
    have hX_le : ∀ z ∈ X, z ≤ b₀ := fun z hzX ↦ by
      obtain ⟨-, -, hrt⟩ := orderJoinedIn_iff_reflTransGen.mp (hjoined hz₀X hzX)
      induction hrt with
      | refl => exact hz₀b₀
      | @tail u v _ huv ih =>
        obtain ⟨huX, hvX, hcomp⟩ := huv
        rcases hcomp with huv_le | hvu_le
        · have hvy : v ≤ y := (hub_x₀ hvX).trans hx₀y
          obtain ⟨b₁, ⟨hb₁B, hvb₁⟩, -⟩ :=
            (hBsink.isSinkOrthogonal_iff.mp (horth v (hXC hvX))) hvy
          have huy : u ≤ y := (hub_x₀ huX).trans hx₀y
          obtain ⟨_, -, hu_uniq⟩ :=
            (hBsink.isSinkOrthogonal_iff.mp (horth u (hXC huX))) huy
          have hb₁_eq : b₁ = b₀ :=
            (hu_uniq b₁ ⟨hb₁B, huv_le.trans hvb₁⟩).trans (hu_uniq b₀ ⟨hb₀B, ih huX⟩).symm
          exact hb₁_eq ▸ hvb₁
        · exact hvu_le.trans (ih huX)
    have hx₀b₀ : x₀ ≤ b₀ :=
      hmin_x₀ hx₀y (isPosetSink_iff.mp hBsink hb₀B) fun _ hz ↦ hX_le _ hz
    exact ⟨b₀, ⟨hb₀B, hx₀b₀⟩, fun b' ⟨hb'B, hx₀b'⟩ ↦ hb₀_uniq b' ⟨hb'B, (hub_x₀ hz₀X).trans hx₀b'⟩⟩

/-- Unconditional implication `(i) → (iii)` on arbitrary posets: every multicoreflective subset is
closed under local joins of order-connected subsets. -/
theorem IsMulticoreflective.isLocalJoinClosedConnected {C : Set P} (hC : IsMulticoreflective C) :
    IsLocalJoinClosedConnected C :=
  hC.isSinkOrthogonallyClosed.isLocalJoinClosedConnected

@[simp] lemma isSinkOrthogonallyClosed_empty : IsSinkOrthogonallyClosed (∅ : Set P) :=
  isMulticoreflective_empty.isSinkOrthogonallyClosed

@[simp] lemma isSinkOrthogonallyClosed_univ : IsSinkOrthogonallyClosed (Set.univ : Set P) :=
  isMulticoreflective_univ.isSinkOrthogonallyClosed

@[simp] lemma isLocalJoinClosedConnected_empty : IsLocalJoinClosedConnected (∅ : Set P) :=
  isMulticoreflective_empty.isLocalJoinClosedConnected

@[simp] lemma isLocalJoinClosedConnected_univ : IsLocalJoinClosedConnected (Set.univ : Set P) :=
  isMulticoreflective_univ.isLocalJoinClosedConnected

end BorgerPredicates

/-! ### 4. Counterexample Under Existence of Single Local Joins (`SevenElemLocalJoinPoset`) -/

section Counterexample

/-- Every bounded-above order-connected subset of `SevenElemLocalJoinPoset` possesses a local
join in `SevenElemLocalJoinPoset`. -/
theorem sevenElemLocalJoinPoset_forall_bddAbove_exists_isLocalJoin :
    ∀ ⦃X : Set SevenElemLocalJoinPoset⦄, IsOrderConnected X → BddAbove X →
      ∃ x : SevenElemLocalJoinPoset, IsLocalJoin X x := by
  intro X hXconn ⟨y₀, hy₀⟩
  obtain ⟨⟨z₀, hz₀⟩, -⟩ := isOrderConnected_iff.mp hXconn
  by_cases hpy : SevenElemLocalJoinPoset.py ∈ X
  · refine ⟨.py, IsLUB.isLocalJoin ⟨fun z hz ↦ ?_, fun _ hu ↦ hu hpy⟩⟩
    have hy₀_py : y₀ = .py := by
      have hpy_le := hy₀ hpy
      revert hpy_le
      cases y₀ <;> decide
    subst hy₀_py
    exact hy₀ hz
  by_cases hx1 : SevenElemLocalJoinPoset.x1 ∈ X
  · refine ⟨.x1, IsLUB.isLocalJoin ⟨fun z hz ↦ ?_, fun _ hu ↦ hu hx1⟩⟩
    have hy₀_x1 : y₀ = .x1 := by
      have hx1_le := hy₀ hx1
      revert hx1_le
      cases y₀ <;> decide
    subst hy₀_x1
    exact hy₀ hz
  have hnot_top : ∀ z ∈ X, z ≠ .py ∧ z ≠ .x1 := fun z hz ↦
    ⟨fun h ↦ hpy (h ▸ hz), fun h ↦ hx1 (h ▸ hz)⟩
  by_cases hb1 : SevenElemLocalJoinPoset.b1 ∈ X
  · by_cases hb2 : SevenElemLocalJoinPoset.b2 ∈ X
    · refine ⟨.py, isLocalJoin_iff.mpr ⟨fun z hz ↦ ?_, fun y _ u _ hu ↦ ?_⟩⟩
      · obtain ⟨hz_py, hz_x1⟩ := hnot_top z hz
        revert hz_py hz_x1
        cases z <;> decide
      · have hub1 := hu hb1
        have hub2 := hu hb2
        revert hub1 hub2
        cases u <;> decide
    · refine ⟨.b1, IsLUB.isLocalJoin ⟨fun z hz ↦ ?_, fun _ hu ↦ hu hb1⟩⟩
      obtain ⟨hz_py, hz_x1⟩ := hnot_top z hz
      have hzb2 : z ≠ .b2 := fun h ↦ hb2 (h ▸ hz)
      revert hz_py hz_x1 hzb2
      cases z <;> decide
  · by_cases hb2 : SevenElemLocalJoinPoset.b2 ∈ X
    · refine ⟨.b2, IsLUB.isLocalJoin ⟨fun z hz ↦ ?_, fun _ hu ↦ hu hb2⟩⟩
      obtain ⟨hz_py, hz_x1⟩ := hnot_top z hz
      have hzb1 : z ≠ .b1 := fun h ↦ hb1 (h ▸ hz)
      revert hz_py hz_x1 hzb1
      cases z <;> decide
    · have hlow : ∀ z ∈ X, z = .p0 ∨ z = .a1 ∨ z = .a2 := fun z hz ↦ by
        obtain ⟨hz_py, hz_x1⟩ := hnot_top z hz
        have hzb1 : z ≠ .b1 := fun h ↦ hb1 (h ▸ hz)
        have hzb2 : z ≠ .b2 := fun h ↦ hb2 (h ▸ hz)
        revert hz_py hz_x1 hzb1 hzb2
        cases z <;> decide
      by_cases ha1 : SevenElemLocalJoinPoset.a1 ∈ X
      · by_cases ha2 : SevenElemLocalJoinPoset.a2 ∈ X
        · refine ⟨.x1, isLocalJoin_iff.mpr ⟨fun z hz ↦ ?_, fun y hx1y u huy hu ↦ ?_⟩⟩
          · rcases hlow z hz with rfl | rfl | rfl <;> decide
          · have hy : y = .x1 := by
              revert hx1y
              cases y <;> decide
            subst hy
            have hua1 := hu ha1
            have hua2 := hu ha2
            revert huy hua1 hua2
            cases u <;> decide
        · refine ⟨.a1, IsLUB.isLocalJoin ⟨fun z hz ↦ ?_, fun _ hu ↦ hu ha1⟩⟩
          rcases hlow z hz with rfl | rfl | rfl
          · decide
          · decide
          · exact absurd hz ha2
      · by_cases ha2 : SevenElemLocalJoinPoset.a2 ∈ X
        · refine ⟨.a2, IsLUB.isLocalJoin ⟨fun z hz ↦ ?_, fun _ hu ↦ hu ha2⟩⟩
          rcases hlow z hz with rfl | rfl | rfl
          · decide
          · exact absurd hz ha1
          · decide
        · have hz₀_eq : z₀ = .p0 := by
            rcases hlow z₀ hz₀ with rfl | rfl | rfl
            · rfl
            · exact absurd hz₀ ha1
            · exact absurd hz₀ ha2
          subst hz₀_eq
          refine ⟨.p0, IsLUB.isLocalJoin ⟨fun z hz ↦ ?_, fun _ hu ↦ hu hz₀⟩⟩
          rcases hlow z hz with rfl | rfl | rfl
          · decide
          · exact absurd hz ha1
          · exact absurd hz ha2

/-- The subset `SevenElemLocalJoinPoset.subC = {.p0, .a1, .a2, .x1}` satisfies Börger's
sink-orthogonality closure condition `(ii)`. -/
theorem isSinkOrthogonallyClosed_sevenElemLocalJoinPoset_subC :
    IsSinkOrthogonallyClosed SevenElemLocalJoinPoset.subC := by
  intro a ha
  have hb1_orth : ∀ c ∈ SevenElemLocalJoinPoset.subC,
      IsSinkOrthogonal c .py ({.b1} : Set SevenElemLocalJoinPoset) := by
    intro c hc
    rw [isSinkOrthogonal_singleton_iff (by decide)]
    rcases SevenElemLocalJoinPoset.mem_subC_iff.mp hc with rfl | rfl | rfl | rfl <;> decide
  have hb2_orth : ∀ c ∈ SevenElemLocalJoinPoset.subC,
      IsSinkOrthogonal c .py ({.b2} : Set SevenElemLocalJoinPoset) := by
    intro c hc
    rw [isSinkOrthogonal_singleton_iff (by decide)]
    rcases SevenElemLocalJoinPoset.mem_subC_iff.mp hc with rfl | rfl | rfl | rfl <;> decide
  cases a with
  | p0 | a1 | a2 | x1 => simp [SevenElemLocalJoinPoset.mem_subC_iff]
  | b1 =>
    have h := (isSinkOrthogonal_singleton_iff (by decide)).mp
      (ha .py {.b2} (isPosetSink_singleton_iff.mpr (by decide)) hb2_orth)
    exact absurd (h (by decide)) (by decide)
  | b2 =>
    have h := (isSinkOrthogonal_singleton_iff (by decide)).mp
      (ha .py {.b1} (isPosetSink_singleton_iff.mpr (by decide)) hb1_orth)
    exact absurd (h (by decide)) (by decide)
  | py =>
    have h := (isSinkOrthogonal_singleton_iff (by decide)).mp
      (ha .py {.b1} (isPosetSink_singleton_iff.mpr (by decide)) hb1_orth)
    exact absurd (h (by decide)) (by decide)

/-- The subset `SevenElemLocalJoinPoset.subC = {.p0, .a1, .a2, .x1}` is closed under local joins of
order-connected subsets (condition `(iii)`). -/
theorem isLocalJoinClosedConnected_sevenElemLocalJoinPoset_subC :
    IsLocalJoinClosedConnected SevenElemLocalJoinPoset.subC :=
  isSinkOrthogonallyClosed_sevenElemLocalJoinPoset_subC.isLocalJoinClosedConnected

/-- The subset `SevenElemLocalJoinPoset.subC = {.p0, .a1, .a2, .x1}` is not multicoreflective in
`SevenElemLocalJoinPoset`, witnessed at `.py` where `.a1` and `.a2` are distinct maximal elements of
`subC` below `.py` sharing the lower bound `.p0 ∈ subC`. -/
theorem not_isMulticoreflective_sevenElemLocalJoinPoset_subC :
    ¬ IsMulticoreflective SevenElemLocalJoinPoset.subC := by
  intro h
  obtain ⟨B, hBC, hBsink, horth⟩ := isMulticoreflective_iff.mp h .py
  have hB_eq := eq_setOf_maximal_of_isPosetSink_of_forall_isSinkOrthogonal hBC hBsink horth
  have ha1B : SevenElemLocalJoinPoset.a1 ∈ B := by
    rw [hB_eq]
    refine ⟨⟨by simp, by decide⟩, fun y ⟨hyC, hypy⟩ ha1y ↦ ?_⟩
    rcases SevenElemLocalJoinPoset.mem_subC_iff.mp hyC with rfl | rfl | rfl | rfl <;>
      (revert hypy ha1y; decide)
  have ha2B : SevenElemLocalJoinPoset.a2 ∈ B := by
    rw [hB_eq]
    refine ⟨⟨by simp, by decide⟩, fun y ⟨hyC, hypy⟩ ha2y ↦ ?_⟩
    rcases SevenElemLocalJoinPoset.mem_subC_iff.mp hyC with rfl | rfl | rfl | rfl <;>
      (revert hypy ha2y; decide)
  obtain ⟨_, -, hp0_uniq⟩ :=
    (hBsink.isSinkOrthogonal_iff.mp (horth .p0 (by simp))) (by decide)
  have heq : SevenElemLocalJoinPoset.a1 = .a2 :=
    (hp0_uniq .a1 ⟨ha1B, by decide⟩).trans (hp0_uniq .a2 ⟨ha2B, by decide⟩).symm
  exact absurd heq (by decide)

/-- Counterexample to the single-local-join converse in `main.tex` line 1064: there exists a poset
`P` in which every bounded-above order-connected subset has a local join, together with a subset
`C : Set P` satisfying both `IsSinkOrthogonallyClosed C` and `IsLocalJoinClosedConnected C`, such
that `¬ IsMulticoreflective C`. -/
theorem exists_poset_has_localJoin_and_closed_not_multicoreflective :
    ∃ (P : Type) (_ : PartialOrder P) (C : Set P),
      (∀ ⦃X : Set P⦄, IsOrderConnected X → BddAbove X → ∃ x : P, IsLocalJoin X x) ∧
      IsSinkOrthogonallyClosed C ∧
      IsLocalJoinClosedConnected C ∧
      ¬ IsMulticoreflective C :=
  ⟨SevenElemLocalJoinPoset, inferInstance, SevenElemLocalJoinPoset.subC,
    sevenElemLocalJoinPoset_forall_bddAbove_exists_isLocalJoin,
    isSinkOrthogonallyClosed_sevenElemLocalJoinPoset_subC,
    isLocalJoinClosedConnected_sevenElemLocalJoinPoset_subC,
    not_isMulticoreflective_sevenElemLocalJoinPoset_subC⟩

end Counterexample

/-! ### 5. Connected Multicolimits and the Sharp Poset Specialization of Börger's Theorem -/

section ConnectedMulticolimits

/-- A partially ordered set `P` *has connected multicolimits* when for every order-connected subset
`X ⊆ P` and every upper bound `y` of `X`, there exists a local join `x` of `X` with `x ≤ y`. -/
def HasConnectedMulticolimits (P : Type*) [PartialOrder P] : Prop :=
  ∀ ⦃X : Set P⦄, IsOrderConnected X → ∀ ⦃y : P⦄, y ∈ upperBounds X →
    ∃ x : P, x ≤ y ∧ IsLocalJoin X x

lemma hasConnectedMulticolimits_def (P : Type*) [PartialOrder P] :
    HasConnectedMulticolimits P ↔
      ∀ ⦃X : Set P⦄, IsOrderConnected X → ∀ ⦃y : P⦄, y ∈ upperBounds X →
        ∃ x : P, x ≤ y ∧ IsLocalJoin X x := Iff.rfl

lemma hasConnectedMulticolimits_iff {P : Type*} [PartialOrder P] :
    HasConnectedMulticolimits P ↔
      ∀ ⦃X : Set P⦄, IsOrderConnected X → ∀ ⦃y : P⦄, y ∈ upperBounds X →
        ∃ x : P, x ≤ y ∧ IsLocalJoin X x := Iff.rfl

/-- `SevenElemLocalJoinPoset` fails `HasConnectedMulticolimits`, witnessed by the order-connected
subset `{.p0, .a1, .a2}` and its upper bound `.py`. -/
theorem not_hasConnectedMulticolimits_sevenElemLocalJoinPoset :
    ¬ HasConnectedMulticolimits SevenElemLocalJoinPoset := by
  intro hP
  let X : Set SevenElemLocalJoinPoset := {.p0, .a1, .a2}
  have hp0X : SevenElemLocalJoinPoset.p0 ∈ X := by simp [X]
  have hto_p0 : ∀ z ∈ X, OrderJoinedIn X .p0 z := fun z hz ↦
    orderJoinedIn_iff_reflTransGen.mpr ⟨hp0X, hz, Relation.ReflTransGen.single
      ⟨hp0X, hz, Or.inl (by rcases hz with rfl | rfl | rfl <;> decide)⟩⟩
  have hXconn : IsOrderConnected X :=
    isOrderConnected_iff.mpr ⟨⟨.p0, hp0X⟩, fun u hu v hv ↦ (hto_p0 u hu).symm.trans (hto_p0 v hv)⟩
  have hpy_ub : SevenElemLocalJoinPoset.py ∈ upperBounds X := fun z hz ↦ by
    rcases hz with rfl | rfl | rfl <;> decide
  obtain ⟨x, hxpy, hxlj⟩ := hP hXconn hpy_ub
  obtain ⟨hub, hmin⟩ := isLocalJoin_iff.mp hxlj
  have ha1x : SevenElemLocalJoinPoset.a1 ≤ x := hub (by simp [X])
  have ha2x : SevenElemLocalJoinPoset.a2 ≤ x := hub (by simp [X])
  have hxb1 : x ≤ .b1 := hmin hxpy (by decide) fun z hz ↦ by
    rcases hz with rfl | rfl | rfl <;> decide
  have hxb2 : x ≤ .b2 := hmin hxpy (by decide) fun z hz ↦ by
    rcases hz with rfl | rfl | rfl <;> decide
  revert hxpy ha1x ha2x hxb1 hxb2
  cases x <;> decide

private lemma orderJoinedIn_pair_of_le {P : Type*} [PartialOrder P] {X : Set P} {a b : P}
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≤ b ∨ b ≤ a) : OrderJoinedIn X a b :=
  orderJoinedIn_iff_reflTransGen.mpr ⟨ha, hb, Relation.ReflTransGen.single ⟨ha, hb, hab⟩⟩

private lemma isOrderConnected_preimage_Iic {P : Type*} [PartialOrder P] {X : Set P} {y : P}
    (hX : IsOrderConnected X) (hy : y ∈ upperBounds X) :
    IsOrderConnected (Subtype.val ⁻¹' X : Set (Set.Iic y)) := by
  have hlift : ∀ {a b : P} (ha : a ∈ X) (hb : b ∈ X),
      Relation.ReflTransGen (fun p q ↦ p ∈ X ∧ q ∈ X ∧ (p ≤ q ∨ q ≤ p)) a b →
      Relation.ReflTransGen (fun p q : Set.Iic y ↦ p.1 ∈ X ∧ q.1 ∈ X ∧ (p ≤ q ∨ q ≤ p))
        ⟨a, hy ha⟩ ⟨b, hy hb⟩ := by
    intro a b ha hb hrt
    induction hrt with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c d _ hcd ih => exact (ih hcd.1).tail ⟨hcd.1, hcd.2.1, hcd.2.2⟩
  obtain ⟨⟨z₀, hz₀X⟩, hjoined⟩ := isOrderConnected_iff.mp hX
  refine isOrderConnected_iff.mpr ⟨⟨⟨z₀, hy hz₀X⟩, hz₀X⟩, fun u huX v hvX ↦ ?_⟩
  obtain ⟨-, -, hrt⟩ := orderJoinedIn_iff_reflTransGen.mp (hjoined huX hvX)
  exact orderJoinedIn_iff_reflTransGen.mpr ⟨huX, hvX, hlift huX hvX hrt⟩

private lemma orderJoinedIn_component_self {P : Type*} [PartialOrder P] {S : Set P} {c d : P}
    (hcS : c ∈ S) (hcd : OrderJoinedIn S c d) :
    OrderJoinedIn {w : P | OrderJoinedIn S c w} c d := by
  let X : Set P := {w : P | OrderJoinedIn S c w}
  have hcX : c ∈ X := OrderJoinedIn.refl hcS
  obtain ⟨-, -, hrt⟩ := orderJoinedIn_iff_reflTransGen.mp hcd
  refine orderJoinedIn_iff_reflTransGen.mpr ⟨hcX, hcd, ?_⟩
  induction hrt with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v hcu huv ih =>
    have huX : u ∈ X := orderJoinedIn_iff_reflTransGen.mpr ⟨hcS, huv.1, hcu⟩
    have hvX : v ∈ X := orderJoinedIn_iff_reflTransGen.mpr ⟨hcS, huv.2.1, hcu.tail huv⟩
    exact (ih huX).tail ⟨huX, hvX, huv.2.2⟩

/-- Equivalence between Börger's connected-multicolimit condition on a poset `P` and the chainmail
property of every principal downset `Set.Iic y`. -/
theorem hasConnectedMulticolimits_iff_forall_Iic_isChainmail (P : Type*) [PartialOrder P] :
    HasConnectedMulticolimits P ↔ ∀ y : P, IsChainmail (Set.Iic y) := by
  refine ⟨fun hP y ↦ (isChainmail_iff (Set.Iic y)).mpr fun M hM ↦ ?_, fun hIic X hX y hy ↦ ?_⟩
  · obtain ⟨⟨m₀, hm₀M⟩, hpath⟩ := isMailConnected_iff.mp hM
    let M₀ : Set P := (↑) '' M
    let X : Set P := M₀ ∪ {q : P | ∃ u ∈ M₀, ∃ v ∈ M₀, q ≤ u ∧ q ≤ v}
    have hm₀X : m₀.1 ∈ X := Or.inl ⟨m₀, hm₀M, rfl⟩
    have hto_m₀ : ∀ m ∈ M, OrderJoinedIn X m₀.1 m.1 := fun m hmM ↦ by
      obtain ⟨-, -, hrt⟩ := mailJoinedIn_iff_reflTransGen.mp (hpath hm₀M hmM)
      induction hrt with
      | refl => exact OrderJoinedIn.refl hm₀X
      | @tail u v _ huv ih =>
        obtain ⟨huM, hvM, q, hqu, hqv⟩ := huv
        have huX : u.1 ∈ X := Or.inl ⟨u, huM, rfl⟩
        have hvX : v.1 ∈ X := Or.inl ⟨v, hvM, rfl⟩
        have hqX : q.1 ∈ X :=
          Or.inr ⟨u.1, ⟨u, huM, rfl⟩, v.1, ⟨v, hvM, rfl⟩, hqu, hqv⟩
        exact (ih huM).trans ((orderJoinedIn_pair_of_le huX hqX (Or.inr hqu)).trans
          (orderJoinedIn_pair_of_le hqX hvX (Or.inl hqv)))
    have hall_m₀ : ∀ z ∈ X, OrderJoinedIn X m₀.1 z := by
      rintro z (⟨m, hmM, rfl⟩ | ⟨u, ⟨mu, hmuM, rfl⟩, _, _, hqu, -⟩)
      · exact hto_m₀ m hmM
      · exact (hto_m₀ mu hmuM).trans
          (orderJoinedIn_pair_of_le (Or.inl ⟨mu, hmuM, rfl⟩)
            (Or.inr ⟨mu.1, ⟨mu, hmuM, rfl⟩, mu.1, ⟨mu, hmuM, rfl⟩, hqu, hqu⟩) (Or.inr hqu))
    have hXconn : IsOrderConnected X :=
      isOrderConnected_iff.mpr ⟨⟨m₀.1, hm₀X⟩, fun u hu v hv ↦
        (hall_m₀ u hu).symm.trans (hall_m₀ v hv)⟩
    have hub_eq : ∀ w : P, w ∈ upperBounds X ↔ ∀ m ∈ M, m.1 ≤ w := fun w ↦
      ⟨fun hw m hmM ↦ hw (Or.inl ⟨m, hmM, rfl⟩), fun hw z hz ↦ by
        rcases hz with ⟨m, hmM, rfl⟩ | ⟨_, ⟨m, hmM, rfl⟩, _, -, hqu, -⟩
        · exact hw m hmM
        · exact hqu.trans (hw m hmM)⟩
    obtain ⟨x, hxy, hxlj⟩ := hP hXconn ((hub_eq y).mpr fun m _ ↦ m.2)
    obtain ⟨hub_x, hmin_x⟩ := isLocalJoin_iff.mp hxlj
    refine ⟨⟨x, hxy⟩, fun m hmM ↦ hub_x (Or.inl ⟨m, hmM, rfl⟩), fun u hu ↦ ?_⟩
    exact hmin_x hxy u.2 ((hub_eq u.1).mpr fun m hmM ↦ hu hmM)
  · have hXy : IsMailConnected (Subtype.val ⁻¹' X : Set (Set.Iic y)) :=
      (isOrderConnected_preimage_Iic hX hy).isMailConnected
    obtain ⟨⟨x, hxy⟩, hx_lub⟩ := (isChainmail_iff (Set.Iic y)).mp (hIic y) hXy
    have hx_ub : ∀ ⦃z⦄, z ∈ X → z ≤ x := fun z hz ↦ @hx_lub.1 ⟨z, hy hz⟩ hz
    refine ⟨x, hxy, isLocalJoin_iff.mpr ⟨hx_ub, fun y' hxy' u huy' hu ↦ ?_⟩⟩
    have hy' : y' ∈ upperBounds X := fun _ hz ↦ (hx_ub hz).trans hxy'
    have hXy' : IsMailConnected (Subtype.val ⁻¹' X : Set (Set.Iic y')) :=
      (isOrderConnected_preimage_Iic hX hy').isMailConnected
    obtain ⟨⟨x', hx'y'⟩, hx'_lub⟩ := (isChainmail_iff (Set.Iic y')).mp (hIic y') hXy'
    have hx'x : x' ≤ x := @hx'_lub.2 ⟨x, hxy'⟩ fun _ hz ↦ hx_ub hz
    have hx'u : x' ≤ u := @hx'_lub.2 ⟨u, huy'⟩ fun _ hz ↦ hu hz
    have hxx' : x ≤ x' :=
      @hx_lub.2 ⟨x', hx'x.trans hxy⟩ fun z hz ↦ @hx'_lub.1 ⟨z.1, hy' hz⟩ hz
    exact hxx'.trans hx'u

/-- Converse implication `(iii) → (i)` under Börger's connected-multicolimit hypothesis: if `P` has
connected multicolimits and `C : Set P` is closed under local joins of order-connected subsets, then
`C` is multicoreflective in `P`. -/
theorem IsLocalJoinClosedConnected.isMulticoreflective {P : Type*} [PartialOrder P]
    (hP : HasConnectedMulticolimits P) {C : Set P} (hC : IsLocalJoinClosedConnected C) :
    IsMulticoreflective C := by
  rw [isMulticoreflective_iff]
  intro x
  let B : Set P := {b : P | Maximal (fun y ↦ y ∈ C ∧ y ≤ x) b}
  have hBC : B ⊆ C := fun _ (hb : Maximal (fun y ↦ y ∈ C ∧ y ≤ x) _) ↦ hb.prop.1
  have hBsink : IsPosetSink x B :=
    isPosetSink_iff.mpr fun _ (hb : Maximal (fun y ↦ y ∈ C ∧ y ≤ x) _) ↦ hb.prop.2
  refine ⟨B, hBC, hBsink, fun c hc ↦ ?_⟩
  rw [hBsink.isSinkOrthogonal_iff]
  intro hcx
  let S : Set P := {d : P | d ∈ C ∧ d ≤ x}
  have hcS : c ∈ S := ⟨hc, hcx⟩
  let X : Set P := {d : P | OrderJoinedIn S c d}
  have hcX : c ∈ X := OrderJoinedIn.refl hcS
  have hXS : X ⊆ S := fun _ hd ↦ (orderJoinedIn_iff_reflTransGen.mp hd).2.1
  have hXC : X ⊆ C := fun _ hd ↦ (hXS hd).1
  have hx_ub : x ∈ upperBounds X := fun _ hd ↦ (hXS hd).2
  have hXconn : IsOrderConnected X :=
    isOrderConnected_iff.mpr ⟨⟨c, hcX⟩, fun u hu v hv ↦
      (orderJoinedIn_component_self hcS hu).symm.trans (orderJoinedIn_component_self hcS hv)⟩
  obtain ⟨m, hmx, hm_lj⟩ := hP hXconn hx_ub
  have hmC : m ∈ C := hC hXC hXconn hm_lj
  obtain ⟨hub_m, -⟩ := isLocalJoin_iff.mp hm_lj
  have hcm : c ≤ m := hub_m hcX
  have hdom : ∀ y ∈ C, y ≤ x → c ≤ y → y ≤ m := fun y hyC hyx hcy ↦
    hub_m (orderJoinedIn_pair_of_le hcS ⟨hyC, hyx⟩ (Or.inl hcy))
  have hmB : m ∈ B :=
    ⟨⟨hmC, hmx⟩, fun y ⟨hyC, hyx⟩ hmy ↦ hdom y hyC hyx (hcm.trans hmy)⟩
  refine ⟨m, ⟨hmB, hcm⟩, fun b' ⟨(hb'B : Maximal (fun y ↦ y ∈ C ∧ y ≤ x) b'), hcb'⟩ ↦ ?_⟩
  have hb'm : b' ≤ m := hdom b' hb'B.prop.1 hb'B.prop.2 hcb'
  exact le_antisymm hb'm (hb'B.le_of_ge ⟨hmC, hmx⟩ hb'm)

/-- Converse implication `(ii) → (i)` under Börger's connected-multicolimit hypothesis. -/
theorem IsSinkOrthogonallyClosed.isMulticoreflective {P : Type*} [PartialOrder P]
    (hP : HasConnectedMulticolimits P) {C : Set P} (hC : IsSinkOrthogonallyClosed C) :
    IsMulticoreflective C :=
  hC.isLocalJoinClosedConnected.isMulticoreflective hP

/-- Poset specialization of Börger's multicoreflectivity characterization: on any poset `P` with
connected multicolimits, multicoreflectivity, sink-orthogonality closure, and closure under local
joins of order-connected subsets are equivalent for every `C : Set P`. -/
theorem borger_poset_tfae {P : Type*} [PartialOrder P] (hP : HasConnectedMulticolimits P)
    (C : Set P) :
    List.TFAE [IsMulticoreflective C, IsSinkOrthogonallyClosed C,
      IsLocalJoinClosedConnected C] := by
  tfae_have 1 → 2 := IsMulticoreflective.isSinkOrthogonallyClosed
  tfae_have 2 → 3 := IsSinkOrthogonallyClosed.isLocalJoinClosedConnected
  tfae_have 3 → 1 := IsLocalJoinClosedConnected.isMulticoreflective hP
  tfae_finish

end ConnectedMulticolimits

/-! ### 6. Intended-Domain Non-Vacuity: Complete Lattices and Topless Posets -/

section NonVacuity

/-- Every complete lattice has connected multicolimits, witnessed by global suprema `sSup X`. -/
theorem hasConnectedMulticolimits_of_completeLattice (L : Type*) [CompleteLattice L] :
    HasConnectedMulticolimits L :=
  fun X _ _ hy ↦ ⟨sSup X, sSup_le hy, IsLUB.isLocalJoin (isLUB_sSup X)⟩

/-- Complete-lattice specialization of Börger's theorem: on any complete lattice `L`, connectivity,
multicoreflectivity, sink-orthogonality closure, and closure under local joins of order-connected
subsets are equivalent for every `C : Set L`. -/
theorem borger_completeLattice_tfae {L : Type*} [CompleteLattice L] (C : Set L) :
    List.TFAE [IsConnectivity C, IsMulticoreflective C, IsSinkOrthogonallyClosed C,
      IsLocalJoinClosedConnected C] := by
  tfae_have 1 ↔ 2 := isMulticoreflective_iff_isConnectivity.symm
  tfae_have 2 → 3 := IsMulticoreflective.isSinkOrthogonallyClosed
  tfae_have 3 → 4 := IsSinkOrthogonallyClosed.isLocalJoinClosedConnected
  tfae_have 4 → 2 :=
    IsLocalJoinClosedConnected.isMulticoreflective (hasConnectedMulticolimits_of_completeLattice L)
  tfae_finish

private lemma exists_isLUB_of_finite_bot_sup {α : Type*} [Finite α] [PartialOrder α]
    (hbot : ∃ b : α, ∀ x : α, b ≤ x)
    (hsup : ∀ a b : α, ∃ c : α, ∀ u : α, c ≤ u ↔ a ≤ u ∧ b ≤ u) (M : Set α) :
    ∃ a : α, IsLUB M a := by
  classical
  let _ := Fintype.ofFinite α
  obtain ⟨bot, hbot_le⟩ := hbot
  suffices ∀ s : Finset α, ∃ a : α, IsLUB (↑s : Set α) a by
    simpa using this M.toFinset
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨bot, fun _ hx ↦ False.elim (by simp at hx), fun u _ ↦ hbot_le u⟩
  | @insert x s' _ ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, hc⟩ := hsup x b
    refine ⟨c, fun z hz ↦ ?_, fun u hu ↦
      (hc u).mpr ⟨hu (by simp), hb.2 fun z hz ↦ hu (by simp [hz])⟩⟩
    rcases Finset.mem_coe.mp hz |> Finset.mem_insert.mp with rfl | hzs'
    · exact ((hc c).mp le_rfl).1
    · exact (hb.1 hzs').trans ((hc c).mp le_rfl).2

/-- The dual poset `SevenElemChainmailᵒᵈ` has no top element (since `.e1` and `.e4` are distinct
minimal elements of `SevenElemChainmail`), and hence is not a complete lattice. -/
theorem not_exists_top_sevenElemChainmail_dual :
    ¬ ∃ t : SevenElemChainmailᵒᵈ, ∀ x : SevenElemChainmailᵒᵈ, x ≤ t := by
  rintro ⟨t, ht⟩
  have h1 : OrderDual.ofDual t ≤ SevenElemChainmail.e1 := ht (OrderDual.toDual .e1)
  have h4 : OrderDual.ofDual t ≤ SevenElemChainmail.e4 := ht (OrderDual.toDual .e4)
  revert h1 h4
  cases OrderDual.ofDual t <;> decide

/-- The topless finite poset `SevenElemChainmailᵒᵈ` satisfies `HasConnectedMulticolimits`, providing
a non-complete-lattice intended-domain witness for `borger_poset_tfae`. -/
theorem hasConnectedMulticolimits_sevenElemChainmail_dual :
    HasConnectedMulticolimits SevenElemChainmailᵒᵈ := by
  rw [hasConnectedMulticolimits_iff_forall_Iic_isChainmail]
  intro y
  rw [isChainmail_iff]
  intro M _
  let e : SevenElemChainmail := OrderDual.ofDual y
  refine exists_isLUB_of_finite_bot_sup
    ⟨⟨OrderDual.toDual .e7, by change e ≤ .e7; cases e <;> decide⟩,
      fun ⟨x, _⟩ ↦ by change OrderDual.ofDual x ≤ .e7; cases OrderDual.ofDual x <;> decide⟩
    (fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_) M
  have hbin : ∀ e a' b' : SevenElemChainmail, e ≤ a' → e ≤ b' →
      ∃ c : SevenElemChainmail, e ≤ c ∧
        ∀ u : SevenElemChainmail, e ≤ u → (u ≤ c ↔ u ≤ a' ∧ u ≤ b') := by
    intro e
    cases e <;> decide
  obtain ⟨c, hec, hc⟩ := hbin e (OrderDual.ofDual a) (OrderDual.ofDual b) ha hb
  exact ⟨⟨OrderDual.toDual c, hec⟩, fun ⟨u, hu⟩ ↦ hc (OrderDual.ofDual u) hu⟩

/-- In `SevenElemChainmailᵒᵈ`, the order-connected subset `{toDual .e7, toDual .e5, toDual .e6}` has
two distinct local joins (`toDual .e3` and `toDual .e4`) and no global least upper bound, showing
that connected multicolimits genuinely diverge from single global joins. -/
theorem exists_two_isLocalJoin_sevenElemChainmail_dual :
    ∃ (X : Set SevenElemChainmailᵒᵈ) (x₁ x₂ : SevenElemChainmailᵒᵈ),
      IsOrderConnected X ∧ x₁ ≠ x₂ ∧ IsLocalJoin X x₁ ∧ IsLocalJoin X x₂ ∧ ¬ ∃ x, IsLUB X x := by
  let X : Set SevenElemChainmailᵒᵈ :=
    {OrderDual.toDual .e7, OrderDual.toDual .e5, OrderDual.toDual .e6}
  have he7X : OrderDual.toDual SevenElemChainmail.e7 ∈ X := by simp [X]
  have hto : ∀ z ∈ X, OrderJoinedIn X (OrderDual.toDual .e7) z := fun z hz ↦
    orderJoinedIn_pair_of_le he7X hz (Or.inl (by
      rcases hz with rfl | rfl | rfl <;> decide))
  have hXconn : IsOrderConnected X :=
    isOrderConnected_iff.mpr ⟨⟨OrderDual.toDual .e7, he7X⟩,
      fun u hu v hv ↦ (hto u hu).symm.trans (hto v hv)⟩
  have hlj3 : IsLocalJoin X (OrderDual.toDual .e3) := by
    refine isLocalJoin_iff.mpr ⟨fun z hz ↦ by rcases hz with rfl | rfl | rfl <;> decide,
      fun y h3y u huy hu ↦ ?_⟩
    have hue5 : OrderDual.ofDual u ≤ .e5 := @hu (OrderDual.toDual .e5) (by simp [X])
    have hue6 : OrderDual.ofDual u ≤ .e6 := @hu (OrderDual.toDual .e6) (by simp [X])
    change OrderDual.ofDual y ≤ .e3 at h3y
    change OrderDual.ofDual y ≤ OrderDual.ofDual u at huy
    change OrderDual.ofDual u ≤ .e3
    revert h3y huy hue5 hue6
    cases OrderDual.ofDual y <;> cases OrderDual.ofDual u <;> decide
  have hlj4 : IsLocalJoin X (OrderDual.toDual .e4) := by
    refine isLocalJoin_iff.mpr ⟨fun z hz ↦ by rcases hz with rfl | rfl | rfl <;> decide,
      fun y h4y u huy hu ↦ ?_⟩
    have hue5 : OrderDual.ofDual u ≤ .e5 := @hu (OrderDual.toDual .e5) (by simp [X])
    have hue6 : OrderDual.ofDual u ≤ .e6 := @hu (OrderDual.toDual .e6) (by simp [X])
    change OrderDual.ofDual y ≤ .e4 at h4y
    change OrderDual.ofDual y ≤ OrderDual.ofDual u at huy
    change OrderDual.ofDual u ≤ .e4
    revert h4y huy hue5 hue6
    cases OrderDual.ofDual y <;> cases OrderDual.ofDual u <;> decide
  refine ⟨X, OrderDual.toDual .e3, OrderDual.toDual .e4, hXconn, by decide, hlj3, hlj4, ?_⟩
  rintro ⟨x, hx⟩
  have hx3 : x ≤ OrderDual.toDual .e3 := hx.2 hlj3.mem_upperBounds
  have hx4 : x ≤ OrderDual.toDual .e4 := hx.2 hlj4.mem_upperBounds
  have hxe5 : OrderDual.toDual SevenElemChainmail.e5 ≤ x := hx.1 (by simp [X])
  have hxe6 : OrderDual.toDual SevenElemChainmail.e6 ≤ x := hx.1 (by simp [X])
  change .e3 ≤ OrderDual.ofDual x at hx3
  change .e4 ≤ OrderDual.ofDual x at hx4
  change OrderDual.ofDual x ≤ .e5 at hxe5
  change OrderDual.ofDual x ≤ .e6 at hxe6
  revert hx3 hx4 hxe5 hxe6
  cases OrderDual.ofDual x <;> decide

end NonVacuity

end Papers.arxiv_2501_19226
