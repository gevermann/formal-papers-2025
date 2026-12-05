module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoumeh Koohestani, Doost Ali Mojdeh,
   Mohsen Ghasemi, Hassan Khodaiemehr, "Some results on perfect codes in Cayley sum graphs",
   arXiv:2505.03952, https://arxiv.org/abs/2505.03952v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2505_03952.CayleySumGraph
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import Mathlib.Data.Fintype.Perm

/-!
# Normal Subgroups, Coset Obstructions, and Quotient Subgroup Perfect Codes

Complete formalization under standard Lean axioms of the structural theory of subgroup perfect
codes in Cayley sum graphs from Section 2 of Koohestani, Mojdeh, Ghasemi, and Khodaiemehr
(`arXiv:2505.03952v1`):

1. **Subgroup restriction and isomorphism invariance**: restricting a normal connection set to an
   intermediate subgroup `K` (`H ≤ K ≤ G`) preserves perfect codes, giving the equivalence between
   `IsSubgroupPerfectCode H` in `G` and in every overgroup `K ≥ H`.
2. **Dihedral family $D_{2(4k+2)}$ and worked figures on $D_{12}$ and $\langle a \rangle$**:
   normal connection set `dihedralEvenOddConnSet k` in `DihedralGroup (4 * k + 2)` for the order-`2`
   central rotation subgroup, restriction to `TauCeti.dihedralRotations (4 * k + 2)`, `5`-regularity
   of $\mathrm{CS}(D_{12}, X)$ at `k = 1`, and the graph isomorphism between
   $\mathrm{CS}(\langle a \rangle, \{a, a^5\})$ and `SimpleGraph.cycleGraph 6` mapping `{1, a ^ 3}`
   onto `{0, 3}`.
3. **Normal subgroup criteria, $S_4 / V_4$ counterexample, and sharp repair**: necessity of
   `[x, G] ⊆ H → ∃ h ∈ H, x * h ∈ Z(G)` for normal subgroup perfect codes, the counterexample
   `permFinFourKleinFour` ($V_4 \trianglelefteq S_4$) to its converse and forward coset obstruction,
   the sharp orbit-stabilizer equivalence for arbitrary groups, exact central-coset equivalence when
   `commutator G ≤ H`, and subgroup perfect codes in commutative groups.
4. **Coset obstructions and quotient correspondence**: sufficiency of a conjugation-invariant left
   coset disjoint from `Z(G)`, sharp negated criteria, and bidirectional quotient correspondence
   between subgroup perfect codes of `G` and `G ⧸ N` when `N ≤ H` and `N` is normal.

## Main declarations

- **Isomorphism and subgroup restriction**: `cayleySumGraphIsoOfMulEquiv`,
  `isSubgroupPerfectCode_map_mulEquiv_iff`, `isPerfectCode_cayleySumGraph_preimage_subtypeVal`,
  `IsSubgroupPerfectCode.subgroupOf`, `isSubgroupPerfectCode_iff_forall_subgroupOf`.
- **Dihedral family and $D_{12}$ figures**: `dihedralEvenOddConnSet`,
  `isNormalSubset_dihedralEvenOddConnSet`, `isPerfectCode_dihedralEvenOddConnSet`,
  `isSubgroupPerfectCode_zpowers_dihedral_halfTurn`,
  `isSubgroupPerfectCode_subgroupOf_dihedralRotations`, `dihedralEvenOddConnSet_one_eq`,
  `isRegularOfDegree_five_cayleySumGraph_dihedralEvenOddConnSet_one`,
  `preimage_dihedralRotations_dihedralEvenOddConnSet_one_eq`,
  `cayleySumGraphDihedralRotationsSixIsoCycleSix`,
  `image_cayleySumGraphDihedralRotationsSixIsoCycleSix_antipodal`.
- **Normal subgroup criteria and commutative groups**:
  `exists_mul_mem_center_of_isSubgroupPerfectCode`, `isSubgroupPerfectCode_normal_iff`,
  `isSubgroupPerfectCode_normal_iff_of_commutator_le`, `isSubgroupPerfectCode_of_commGroup`.
- **Coset obstructions and $S_4 / V_4$ counterexample**:
  `not_isSubgroupPerfectCode_of_conjInvariant_leftCoset_disjoint_center`,
  `not_isSubgroupPerfectCode_of_commutator_mem_disjoint_center`,
  `not_isSubgroupPerfectCode_normal_iff_commutator`, `not_isSubgroupPerfectCode_normal_iff`,
  `not_isSubgroupPerfectCode_normal_iff_of_commutator_le`, `permFinFourKleinFour`,
  `permFinFourKleinFour_forall_commutator_exists_mul_mem_center`,
  `not_exists_conjInvariant_leftCoset_disjoint_center_permFinFourKleinFour`,
  `not_isSubgroupPerfectCode_permFinFourKleinFour`, `permFinFourKleinFour_counterexample`.
- **Quotient subgroup correspondence**: `IsSubgroupPerfectCode.map_quotientMk'`,
  `IsSubgroupPerfectCode.of_quotient`, `isSubgroupPerfectCode_quotient_iff`.

## Source correspondence

Corresponds to `main.tex` Section 2 (lines 102–331):
- `\label{lem:subgroup}` (lines 111–126): `isPerfectCode_cayleySumGraph_preimage_subtypeVal`,
  `IsSubgroupPerfectCode.subgroupOf`, `isSubgroupPerfectCode_iff_forall_subgroupOf`.
- Dihedral example and `\label{fig:D_12}`, `\label{fig:SubD_12}` (lines 127–222):
  `dihedralEvenOddConnSet`, `isPerfectCode_dihedralEvenOddConnSet`, `dihedralEvenOddConnSet_one_eq`,
  `cayleySumGraphDihedralRotationsSixIsoCycleSix`.
- `\label{xh}` and abelian remark (lines 226–249):
  `exists_mul_mem_center_of_isSubgroupPerfectCode`, `isSubgroupPerfectCode_normal_iff`,
  `isSubgroupPerfectCode_normal_iff_of_commutator_le`, `isSubgroupPerfectCode_of_commGroup`.
- `\label{xH}` and negated commutator remark (lines 250–307):
  `not_isSubgroupPerfectCode_of_conjInvariant_leftCoset_disjoint_center`,
  `not_isSubgroupPerfectCode_normal_iff`, `not_isSubgroupPerfectCode_normal_iff_commutator`,
  `not_isSubgroupPerfectCode_normal_iff_of_commutator_le`, `permFinFourKleinFour_counterexample`.
- `\label{Qutient}` (lines 308–331): `IsSubgroupPerfectCode.map_quotientMk'`,
  `IsSubgroupPerfectCode.of_quotient`, `isSubgroupPerfectCode_quotient_iff`.

## Formalization Notes

- **`\label{xh}` converse and `\label{xH}` forward direction (lines 226–304)**: When $G / H$ is
  nonabelian, a coset $g_i H$ with a non-singleton conjugation orbit in $G / H$ can have a
  nontrivial stabilizer $\{g \in G \mid [g_i, g] \in H\}$ failing to centralize every representative
  of $g_i H$, so $\{g_i^g : g \in G\}$ in line 243 (and $T \cup \{x, x^g\}$ in line 276) can meet
  $g_i H$ in multiple elements. For $G = S_4$ (`Equiv.Perm (Fin 4)`) and $H = V_4$
  (`permFinFourKleinFour`), every $x \in S_4$ with $[x, S_4] \subseteq V_4$ lies in $V_4$ (so
  $x x^{-1} = 1 \in Z(S_4)$ and no conjugation-invariant coset $x V_4$ is disjoint from $Z(S_4)$),
  yet $V_4$ is not a subgroup perfect code of $S_4$ (`permFinFourKleinFour_counterexample`). The
  sharp equivalence for arbitrary groups uses stabilizer centralization on every coset
  (`isSubgroupPerfectCode_normal_iff`, `not_isSubgroupPerfectCode_normal_iff`), and the paper's
  exact conditions hold whenever `commutator G ≤ H`
  (`isSubgroupPerfectCode_normal_iff_of_commutator_le`,
  `not_isSubgroupPerfectCode_normal_iff_of_commutator_le`). Moreover, `\label{Qutient}`(ii) holds
  unconditionally by intersecting lifted normal transversals (`IsSubgroupPerfectCode.of_quotient`).
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2505_03952

/-! ### 1. Group-Isomorphism Invariance and Subgroup Restriction -/

section SubgroupRestriction

private lemma isComplement_iff_forall_existsUnique_leftCoset {G : Type*} [Group G]
    {S : Set G} {H : Subgroup G} :
    Subgroup.IsComplement S (H : Set G) ↔ ∀ g : G, ∃! y : G, y ∈ g • (H : Set G) ∧ y ∈ S := by
  rw [Subgroup.isComplement_iff_existsUnique_mul_inv_mem]
  refine forall_congr' fun g ↦ ⟨fun ⟨⟨t, ht⟩, htS, huniq⟩ ↦ ?_, fun ⟨y, ⟨hyH, hyS⟩, huniq⟩ ↦ ?_⟩
  · refine ⟨g * t⁻¹, ⟨⟨t⁻¹, inv_mem ht, rfl⟩, htS⟩, ?_⟩
    rintro _ ⟨⟨h, hh, rfl⟩, hyS⟩
    have htEq : h⁻¹ = t := Subtype.ext_iff.mp (huniq ⟨h⁻¹, inv_mem hh⟩ (by simpa using hyS))
    change g * h = g * t⁻¹; rw [← inv_inv h, htEq]
  · rcases hyH with ⟨h, hh, rfl⟩
    refine ⟨⟨h⁻¹, inv_mem hh⟩, by simpa using hyS, fun ⟨t, ht⟩ htS ↦ Subtype.ext ?_⟩
    exact inv_eq_iff_eq_inv.mp (mul_left_cancel (huniq (g * t⁻¹) ⟨⟨t⁻¹, inv_mem ht, rfl⟩, htS⟩))

private lemma mem_leftCoset_iff_quotientMk_eq {G : Type*} [Group G] {H : Subgroup G} {g y : G} :
    y ∈ g • (H : Set G) ↔ (y : G ⧸ H) = (g : G ⧸ H) := by
  rw [QuotientGroup.eq]
  exact ⟨fun ⟨k, hk, hEq⟩ ↦ by subst hEq; simpa [mul_assoc] using inv_mem hk,
    fun h ↦ ⟨g⁻¹ * y, by simpa using inv_mem h, mul_inv_cancel_left g y⟩⟩

private lemma isComplement_iff_forall_quotient_existsUnique {G : Type*} [Group G]
    {S : Set G} {H : Subgroup G} :
    Subgroup.IsComplement S (H : Set G) ↔ ∀ q : G ⧸ H, ∃! y : G, y ∈ S ∧ (y : G ⧸ H) = q := by
  rw [isComplement_iff_forall_existsUnique_leftCoset]
  refine ⟨fun h q ↦ ?_, fun h g ↦ ?_⟩
  · induction q using QuotientGroup.induction_on with
    | H g => simpa only [mem_leftCoset_iff_quotientMk_eq, and_comm] using h g
  · simpa only [mem_leftCoset_iff_quotientMk_eq, and_comm] using h (g : G ⧸ H)

/-- A multiplicative equivalence `e : G₁ ≃* G₂` induces a graph isomorphism between
`cayleySumGraph X` and `cayleySumGraph (e '' X)`. -/
def cayleySumGraphIsoOfMulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (X : Set G₁) : cayleySumGraph X ≃g cayleySumGraph (e '' X) where
  toEquiv := e.toEquiv
  map_rel_iff' {a b} := by
    change (cayleySumGraph (e '' X)).Adj (e a) (e b) ↔ (cayleySumGraph X).Adj a b
    rw [cayleySumGraph_adj, cayleySumGraph_adj, ne_eq, e.injective.eq_iff, ← map_mul, ← map_mul,
      e.injective.mem_set_image, e.injective.mem_set_image]

@[simp]
theorem cayleySumGraphIsoOfMulEquiv_apply {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (X : Set G₁) (g : G₁) : cayleySumGraphIsoOfMulEquiv e X g = e g := rfl

@[simp]
theorem cayleySumGraphIsoOfMulEquiv_symm_apply {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (X : Set G₁) (g : G₂) :
    (cayleySumGraphIsoOfMulEquiv e X).symm g = e.symm g := rfl

/-- Direct images under multiplicative equivalences preserve normal subsets. -/
theorem IsNormalSubset.image_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] {X : Set G₁}
    (hX : IsNormalSubset X) (e : G₁ ≃* G₂) : IsNormalSubset (e '' X) := by
  rw [isNormalSubset_iff] at hX ⊢
  rintro g _ ⟨x, hx, rfl⟩
  exact ⟨e.symm g⁻¹ * x * e.symm g, by simpa [map_inv] using hX (e.symm g) x hx, by simp [map_mul]⟩

/-- Multiplicative equivalences preserve and reflect normal subsets. -/
theorem isNormalSubset_image_mulEquiv_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    {X : Set G₁} : IsNormalSubset (e '' X) ↔ IsNormalSubset X := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_mulEquiv e⟩
  have himg : e.symm '' (e '' X) = X := by ext x; simp
  exact himg ▸ h.image_mulEquiv e.symm

/-- Multiplicative equivalences preserve and reflect subgroup perfect codes for fixed connection
sets. -/
theorem isPerfectCode_cayleySumGraph_image_mulEquiv_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {X : Set G₁} {H : Subgroup G₁} :
    (cayleySumGraph (e '' X)).IsPerfectCode ((H.map e.toMonoidHom : Subgroup G₂) : Set G₂) ↔
      (cayleySumGraph X).IsPerfectCode (H : Set G₁) := by
  have hcoe : ((H.map e.toMonoidHom : Subgroup G₂) : Set G₂) =
      (cayleySumGraphIsoOfMulEquiv e X) '' (H : Set G₁) := by ext y; simp
  rw [hcoe]; exact (cayleySumGraphIsoOfMulEquiv e X).isPerfectCode_image_iff

/-- Direct image of a subgroup perfect code under a multiplicative equivalence. -/
theorem IsSubgroupPerfectCode.map_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] {H : Subgroup G₁}
    (hH : IsSubgroupPerfectCode H) (e : G₁ ≃* G₂) :
    IsSubgroupPerfectCode (H.map e.toMonoidHom) := by
  rw [isSubgroupPerfectCode_iff] at hH ⊢
  obtain ⟨X, hX, hPC⟩ := hH
  exact ⟨e '' X, hX.image_mulEquiv e, (isPerfectCode_cayleySumGraph_image_mulEquiv_iff e).mpr hPC⟩

/-- Multiplicative equivalences preserve and reflect `IsSubgroupPerfectCode`. -/
theorem isSubgroupPerfectCode_map_mulEquiv_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {H : Subgroup G₁} :
    IsSubgroupPerfectCode (H.map e.toMonoidHom) ↔ IsSubgroupPerfectCode H := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_mulEquiv e⟩
  have hmap : (H.map e.toMonoidHom).map e.symm.toMonoidHom = H := by ext x; simp
  exact hmap ▸ h.map_mulEquiv e.symm

/-- Restricting a normal connection set `X` of `G` to an intermediate subgroup `K` (`H ≤ K`)
preserves the perfect-code property of `H`. -/
theorem isPerfectCode_cayleySumGraph_preimage_subtypeVal {G : Type*} [Group G]
    {H K : Subgroup G} (hHK : H ≤ K) {X : Set G} (hX : IsNormalSubset X)
    (hPC : (cayleySumGraph X).IsPerfectCode (H : Set G)) :
    (cayleySumGraph ((Subtype.val : K → G) ⁻¹' X)).IsPerfectCode
      ((H.subgroupOf K : Subgroup K) : Set K) := by
  have hXK : IsNormalSubset ((Subtype.val : K → G) ⁻¹' X) := hX.preimage_subtypeVal K
  rw [SimpleGraph.isPerfectCode_iff]
  refine ⟨fun c₁ hc₁ c₂ hc₂ hne hadj ↦ ?_, fun k hk ↦ ?_⟩
  · rw [cayleySumGraph_adj_of_isNormalSubset hXK] at hadj
    exact hPC.isIndepSet hc₁ hc₂ (Subtype.coe_ne_coe.mpr hne)
      ((cayleySumGraph_adj_of_isNormalSubset hX c₁.1 c₂.1).mpr
        ⟨Subtype.coe_ne_coe.mpr hne, hadj.2⟩)
  · obtain ⟨c, ⟨hcH, hadj⟩, hcuniq⟩ := hPC.existsUnique_adj (v := (k : G)) hk
    rw [cayleySumGraph_adj_of_isNormalSubset hX] at hadj
    refine ⟨⟨c, hHK hcH⟩, ⟨hcH, (cayleySumGraph_adj_of_isNormalSubset hXK k ⟨c, hHK hcH⟩).mpr
      ⟨fun hEq ↦ hadj.1 (congrArg Subtype.val hEq), hadj.2⟩⟩, fun c' ⟨hc'H, hadj'⟩ ↦ ?_⟩
    rw [cayleySumGraph_adj_of_isNormalSubset hXK] at hadj'
    exact Subtype.ext (hcuniq c'.1 ⟨hc'H, (cayleySumGraph_adj_of_isNormalSubset hX k.1 c'.1).mpr
      ⟨Subtype.coe_ne_coe.mpr hadj'.1, hadj'.2⟩⟩)

/-- If `H` is a subgroup perfect code of `G` and `H ≤ K`, then `H.subgroupOf K` is a subgroup
perfect code of `K`. -/
theorem IsSubgroupPerfectCode.subgroupOf {G : Type*} [Group G] {H K : Subgroup G} (hHK : H ≤ K)
    (hH : IsSubgroupPerfectCode H) : IsSubgroupPerfectCode (H.subgroupOf K) := by
  rw [isSubgroupPerfectCode_iff] at hH ⊢
  obtain ⟨X, hX, hPC⟩ := hH
  exact ⟨(Subtype.val : K → G) ⁻¹' X, hX.preimage_subtypeVal K,
    isPerfectCode_cayleySumGraph_preimage_subtypeVal hHK hX hPC⟩

/-- **Subgroup restriction characterization**: a subgroup `H ≤ G` is a subgroup perfect code of `G`
if and only if `H.subgroupOf K` is a subgroup perfect code of `K` for every subgroup `K` of `G`
containing `H`. -/
theorem isSubgroupPerfectCode_iff_forall_subgroupOf {G : Type*} [Group G] (H : Subgroup G) :
    IsSubgroupPerfectCode H ↔ ∀ K : Subgroup G, H ≤ K → IsSubgroupPerfectCode (H.subgroupOf K) := by
  refine ⟨fun hH K hHK ↦ hH.subgroupOf hHK, fun h ↦ ?_⟩
  have hmap : (H.subgroupOf (⊤ : Subgroup G)).map Subgroup.topEquiv.toMonoidHom = H := by
    ext x; simp [Subgroup.mem_subgroupOf]
  exact hmap ▸ (h ⊤ le_top).map_mulEquiv Subgroup.topEquiv

end SubgroupRestriction

/-! ### 2. Dihedral Family $D_{2(4k+2)}$ and Worked Figures on $D_{12}$ and $\langle a \rangle$ -/

section DihedralExample

/-- Explicit normal connection set in `DihedralGroup (4 * k + 2)` realizing the order-`2` central
rotation subgroup `Subgroup.zpowers (DihedralGroup.r (2 * k + 1))` as a perfect code:
`{r i | 1 ≤ i ≤ k} ∪ {r (-i) | 1 ≤ i ≤ k} ∪ {r (2 * m + 1) * sr 0 | m < 2 * k + 1}`. -/
def dihedralEvenOddConnSet (k : ℕ) : Set (DihedralGroup (4 * k + 2)) :=
  {x | ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ x = DihedralGroup.r (i : ZMod (4 * k + 2))} ∪
    {x | ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ x = DihedralGroup.r (-(i : ZMod (4 * k + 2)))} ∪
    {x | ∃ m : ℕ, m < 2 * k + 1 ∧
      x = DihedralGroup.r ((2 * m + 1 : ℕ) : ZMod (4 * k + 2)) * DihedralGroup.sr 0}

theorem dihedralEvenOddConnSet_def (k : ℕ) :
    dihedralEvenOddConnSet k =
      {x | ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ x = DihedralGroup.r (i : ZMod (4 * k + 2))} ∪
        {x | ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ x = DihedralGroup.r (-(i : ZMod (4 * k + 2)))} ∪
        {x | ∃ m : ℕ, m < 2 * k + 1 ∧
          x = DihedralGroup.r ((2 * m + 1 : ℕ) : ZMod (4 * k + 2)) * DihedralGroup.sr 0} := rfl

@[simp, grind =]
theorem mem_dihedralEvenOddConnSet_iff {k : ℕ} {x : DihedralGroup (4 * k + 2)} :
    x ∈ dihedralEvenOddConnSet k ↔
      ((∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ x = DihedralGroup.r (i : ZMod (4 * k + 2))) ∨
        (∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ x = DihedralGroup.r (-(i : ZMod (4 * k + 2))))) ∨
      ∃ m : ℕ, m < 2 * k + 1 ∧
        x = DihedralGroup.r ((2 * m + 1 : ℕ) : ZMod (4 * k + 2)) * DihedralGroup.sr 0 := Iff.rfl

private lemma r_mem_dihedralEvenOddConnSet_iff {k : ℕ} (u : ZMod (4 * k + 2)) :
    DihedralGroup.r u ∈ dihedralEvenOddConnSet k ↔
      (1 ≤ u.val ∧ u.val ≤ k) ∨ (3 * k + 2 ≤ u.val ∧ u.val ≤ 4 * k + 1) := by
  have _ : NeZero (4 * k + 2) := ⟨by omega⟩
  have hu_lt : u.val < 4 * k + 2 := u.val_lt
  rw [mem_dihedralEvenOddConnSet_iff]; refine ⟨?_, ?_⟩
  · rintro ((⟨i, hi1, hik, hEq⟩ | ⟨i, hi1, hik, hEq⟩) | ⟨_, -, hEq⟩)
    · injection hEq with hu; rw [hu, ZMod.val_natCast_of_lt (by omega)]; exact Or.inl ⟨hi1, hik⟩
    · injection hEq with hu
      have hval : ((i : ZMod (4 * k + 2))).val = i := ZMod.val_natCast_of_lt (by omega)
      have hneg : (-(i : ZMod (4 * k + 2))).val = 4 * k + 2 - i := by
        rw [ZMod.neg_val]; split_ifs with h0
        · exfalso; rw [h0, ZMod.val_zero] at hval; omega
        · rw [hval]
      rw [hu, hneg]; exact Or.inr ⟨by omega, by omega⟩
    · simp at hEq
  · rintro (⟨h1, hk⟩ | ⟨h1, hk⟩)
    · exact Or.inl (Or.inl ⟨u.val, h1, hk, by rw [ZMod.natCast_zmod_val]⟩)
    · refine Or.inl (Or.inr ⟨4 * k + 2 - u.val, by omega, by omega, congrArg DihedralGroup.r ?_⟩)
      apply ZMod.val_injective
      have hval : (((4 * k + 2 - u.val : ℕ) : ZMod (4 * k + 2))).val = 4 * k + 2 - u.val :=
        ZMod.val_natCast_of_lt (by omega)
      rw [ZMod.neg_val]; split_ifs with h0
      · exfalso; rw [h0, ZMod.val_zero] at hval; omega
      · rw [hval]; omega

private lemma sr_mem_dihedralEvenOddConnSet_iff {k : ℕ} (u : ZMod (4 * k + 2)) :
    DihedralGroup.sr u ∈ dihedralEvenOddConnSet k ↔ u.val % 2 = 1 := by
  have _ : NeZero (4 * k + 2) := ⟨by omega⟩
  have hu_lt : u.val < 4 * k + 2 := u.val_lt
  rw [mem_dihedralEvenOddConnSet_iff]; refine ⟨?_, fun hodd ↦ Or.inr ?_⟩
  · rintro ((⟨_, -, -, hEq⟩ | ⟨_, -, -, hEq⟩) | ⟨m, hm, hEq⟩)
    · simp at hEq
    · simp at hEq
    · rw [DihedralGroup.r_mul_sr, zero_sub] at hEq; injection hEq with hu
      have hm_val : (((2 * m + 1 : ℕ) : ZMod (4 * k + 2))).val = 2 * m + 1 :=
        ZMod.val_natCast_of_lt (by omega)
      rw [hu, ZMod.neg_val]; split_ifs with h0
      · exfalso; rw [h0, ZMod.val_zero] at hm_val; omega
      · rw [hm_val]; omega
  · have hneg_val : (-u).val = 4 * k + 2 - u.val := by
      rw [ZMod.neg_val]; split_ifs with h0
      · exfalso; rw [h0, ZMod.val_zero] at hodd; omega
      · rfl
    refine ⟨(-u).val / 2, by omega, ?_⟩
    rw [DihedralGroup.r_mul_sr, zero_sub]; congr 1
    have hm_eq : (2 * ((-u).val / 2) + 1 : ℕ) = (-u).val := by omega
    rw [hm_eq, ZMod.natCast_zmod_val, neg_neg]

/-- The identity `1` does not lie in `dihedralEvenOddConnSet k`. -/
theorem one_notMem_dihedralEvenOddConnSet (k : ℕ) :
    (1 : DihedralGroup (4 * k + 2)) ∉ dihedralEvenOddConnSet k := by
  have _ : NeZero (4 * k + 2) := ⟨by omega⟩
  rw [DihedralGroup.one_def, r_mem_dihedralEvenOddConnSet_iff, ZMod.val_zero]; omega

/-- `dihedralEvenOddConnSet k` is a normal subset of `DihedralGroup (4 * k + 2)`. -/
theorem isNormalSubset_dihedralEvenOddConnSet (k : ℕ) :
    IsNormalSubset (dihedralEvenOddConnSet k) := by
  have _ : NeZero (4 * k + 2) := ⟨by omega⟩
  let π : ZMod (4 * k + 2) →+* ZMod 2 := ZMod.castHom ⟨2 * k + 1, by ring⟩ (ZMod 2)
  have hπ_odd : ∀ v : ZMod (4 * k + 2), v.val % 2 = 1 ↔ π v = 1 := fun v ↦ by
    have hv : π v = (v.val : ZMod 2) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val v]
      exact map_natCast π v.val
    rw [hv, ← ZMod.val_natCast (n := 2) v.val]
    exact ⟨fun h ↦ ZMod.val_injective (n := 2) (h.trans (show 1 = (1 : ZMod 2).val from rfl)),
      fun h ↦ by rw [h]; rfl⟩
  rw [isNormalSubset_iff]; rintro (j | j) (u | u) hx
  · have hEq : (DihedralGroup.r j)⁻¹ * DihedralGroup.r u * DihedralGroup.r j =
        DihedralGroup.r u := by simp [add_comm]
    rwa [hEq]
  · simp only [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
    rw [sr_mem_dihedralEvenOddConnSet_iff, hπ_odd] at hx ⊢
    rw [map_add, sub_neg_eq_add, map_add, hx, add_assoc]
    generalize π j = z; fin_cases z <;> decide
  · simp only [DihedralGroup.inv_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
    rw [mem_dihedralEvenOddConnSet_iff] at hx ⊢
    rcases hx with ((⟨i, h1, hk, hEq⟩ | ⟨i, h1, hk, hEq⟩) | ⟨_, -, hEq⟩)
    · injection hEq with hu
      exact Or.inl (Or.inr ⟨i, h1, hk, congrArg DihedralGroup.r (by rw [hu]; ring)⟩)
    · injection hEq with hu
      exact Or.inl (Or.inl ⟨i, h1, hk, congrArg DihedralGroup.r (by rw [hu]; ring)⟩)
    · simp at hEq
  · simp only [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr]
    rw [sr_mem_dihedralEvenOddConnSet_iff, hπ_odd] at hx ⊢; rw [map_sub, map_sub, hx]
    generalize π j = z; fin_cases z <;> decide

private lemma mem_zpowers_dihedral_halfTurn_iff (k : ℕ) (h : DihedralGroup (4 * k + 2)) :
    h ∈ Subgroup.zpowers (DihedralGroup.r ((2 * k + 1 : ℕ) : ZMod (4 * k + 2))) ↔
      h = 1 ∨ h = DihedralGroup.r ((2 * k + 1 : ℕ) : ZMod (4 * k + 2)) := by
  set z : DihedralGroup (4 * k + 2) := DihedralGroup.r ((2 * k + 1 : ℕ) : ZMod (4 * k + 2))
  have hz2 : z * z = 1 := by
    rw [DihedralGroup.r_mul_r, ← Nat.cast_add,
      (by ring : 2 * k + 1 + (2 * k + 1) = 4 * k + 2), ZMod.natCast_self, DihedralGroup.r_zero]
  rw [Subgroup.mem_zpowers_iff]; refine ⟨fun ⟨n, hn⟩ ↦ ?_, ?_⟩
  · rw [← hn, ← Int.emod_add_mul_ediv n 2, zpow_add, zpow_mul, zpow_two, hz2, one_zpow, mul_one]
    rcases Int.emod_two_eq_zero_or_one n with h0 | h1
    · exact Or.inl (by rw [h0, zpow_zero])
    · exact Or.inr (by rw [h1, zpow_one])
  · rintro (rfl | rfl); exacts [⟨0, zpow_zero z⟩, ⟨1, zpow_one z⟩]

private lemma r_mem_dihedralEvenOddConnSet_union_one_iff {k : ℕ} (u : ZMod (4 * k + 2)) :
    DihedralGroup.r u ∈ dihedralEvenOddConnSet k ∪ {1} ↔
      u.val ≤ k ∨ (3 * k + 2 ≤ u.val ∧ u.val ≤ 4 * k + 1) := by
  have _ : NeZero (4 * k + 2) := ⟨by omega⟩
  have hu_lt : u.val < 4 * k + 2 := u.val_lt
  rw [Set.mem_union, Set.mem_singleton_iff, DihedralGroup.one_def, DihedralGroup.r.injEq,
    ← ZMod.val_eq_zero, r_mem_dihedralEvenOddConnSet_iff]; omega

/-- `dihedralEvenOddConnSet k ∪ {1}` is a left transversal of the order-`2` central rotation
subgroup `Subgroup.zpowers (DihedralGroup.r (2 * k + 1))` in `DihedralGroup (4 * k + 2)`. -/
theorem isComplement_dihedralEvenOddConnSet_union_one (k : ℕ) :
    Subgroup.IsComplement (dihedralEvenOddConnSet k ∪ {1})
      ((Subgroup.zpowers (DihedralGroup.r ((2 * k + 1 : ℕ) : ZMod (4 * k + 2)))) :
        Set (DihedralGroup (4 * k + 2))) := by
  have _ : NeZero (4 * k + 2) := ⟨by omega⟩
  set c : ZMod (4 * k + 2) := ((2 * k + 1 : ℕ) : ZMod (4 * k + 2))
  have hc_val : c.val = 2 * k + 1 := ZMod.val_natCast_of_lt (by omega)
  have hadd_val : ∀ u : ZMod (4 * k + 2),
      (u + c).val = if u.val ≤ 2 * k then u.val + (2 * k + 1) else u.val - (2 * k + 1) := by
    intro u; have hu_lt : u.val < 4 * k + 2 := u.val_lt
    rw [ZMod.val_add, hc_val]; split_ifs with hle
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hmem_c : ∀ h : DihedralGroup (4 * k + 2),
      h ∈ Subgroup.zpowers (DihedralGroup.r c) → h = 1 ∨ h = DihedralGroup.r c :=
    fun h hh ↦ (mem_zpowers_dihedral_halfTurn_iff k h).mp hh
  rw [isComplement_iff_forall_existsUnique_leftCoset]; rintro (u | u)
  · have hu_lt : u.val < 4 * k + 2 := u.val_lt
    have huc_lt : (u + c).val < 4 * k + 2 := (u + c).val_lt
    have huc := hadd_val u
    by_cases hmem : DihedralGroup.r u ∈ dihedralEvenOddConnSet k ∪ {1}
    · refine ⟨DihedralGroup.r u, ⟨⟨1, one_mem _, mul_one _⟩, hmem⟩, ?_⟩
      rintro _ ⟨⟨h, hh, rfl⟩, hyT⟩; dsimp only [smul_eq_mul] at hyT ⊢
      rcases hmem_c h hh with rfl | rfl
      · exact mul_one _
      · exfalso
        rw [DihedralGroup.r_mul_r, r_mem_dihedralEvenOddConnSet_union_one_iff] at hyT
        rw [r_mem_dihedralEvenOddConnSet_union_one_iff] at hmem; split_ifs at huc <;> omega
    · have hmem' : DihedralGroup.r (u + c) ∈ dihedralEvenOddConnSet k ∪ {1} := by
        rw [r_mem_dihedralEvenOddConnSet_union_one_iff] at hmem ⊢; split_ifs at huc <;> omega
      refine ⟨DihedralGroup.r (u + c), ⟨⟨DihedralGroup.r c, Subgroup.mem_zpowers _, rfl⟩, hmem'⟩,
        ?_⟩
      rintro _ ⟨⟨h, hh, rfl⟩, hyT⟩
      dsimp only [smul_eq_mul] at hyT ⊢; rcases hmem_c h hh with rfl | rfl
      · rw [mul_one] at hyT; exact absurd hyT hmem
      · rfl
  · have hu_lt : u.val < 4 * k + 2 := u.val_lt
    have huc := hadd_val u
    have hsr_iff : ∀ v : ZMod (4 * k + 2),
        DihedralGroup.sr v ∈ dihedralEvenOddConnSet k ∪ {1} ↔ v.val % 2 = 1 := fun v ↦ by
      rw [Set.mem_union, Set.mem_singleton_iff, DihedralGroup.one_def,
        sr_mem_dihedralEvenOddConnSet_iff]; simp
    by_cases hodd : u.val % 2 = 1
    · refine ⟨DihedralGroup.sr u, ⟨⟨1, one_mem _, mul_one _⟩, (hsr_iff u).mpr hodd⟩, ?_⟩
      rintro _ ⟨⟨h, hh, rfl⟩, hyT⟩; dsimp only [smul_eq_mul] at hyT ⊢
      rcases hmem_c h hh with rfl | rfl
      · exact mul_one _
      · exfalso; rw [DihedralGroup.sr_mul_r, hsr_iff] at hyT; split_ifs at huc <;> omega
    · have hodd' : (u + c).val % 2 = 1 := by split_ifs at huc <;> omega
      refine ⟨DihedralGroup.sr (u + c),
        ⟨⟨DihedralGroup.r c, Subgroup.mem_zpowers _, rfl⟩, (hsr_iff (u + c)).mpr hodd'⟩,
        ?_⟩
      rintro _ ⟨⟨h, hh, rfl⟩, hyT⟩
      dsimp only [smul_eq_mul] at hyT ⊢; rcases hmem_c h hh with rfl | rfl
      · rw [mul_one, hsr_iff] at hyT; exact absurd hyT hodd
      · rfl

/-- The central subgroup `Subgroup.zpowers (DihedralGroup.r (2 * k + 1))` of order `2` is a perfect
code in `cayleySumGraph (dihedralEvenOddConnSet k)`. -/
theorem isPerfectCode_dihedralEvenOddConnSet (k : ℕ) :
    (cayleySumGraph (dihedralEvenOddConnSet k)).IsPerfectCode
      ((Subgroup.zpowers (DihedralGroup.r ((2 * k + 1 : ℕ) : ZMod (4 * k + 2)))) :
        Set (DihedralGroup (4 * k + 2))) :=
  isPerfectCode_cayleySumGraph_of_isComplement_of_one_notMem
    (isNormalSubset_dihedralEvenOddConnSet k) (one_notMem_dihedralEvenOddConnSet k)
    (isComplement_dihedralEvenOddConnSet_union_one k)

/-- The order-`2` rotation subgroup `Subgroup.zpowers (DihedralGroup.r (2 * k + 1))` is a subgroup
perfect code of `DihedralGroup (4 * k + 2)`. -/
theorem isSubgroupPerfectCode_zpowers_dihedral_halfTurn (k : ℕ) :
    IsSubgroupPerfectCode
      (Subgroup.zpowers (DihedralGroup.r ((2 * k + 1 : ℕ) : ZMod (4 * k + 2)))) :=
  isSubgroupPerfectCode_iff.mpr ⟨dihedralEvenOddConnSet k,
    isNormalSubset_dihedralEvenOddConnSet k, isPerfectCode_dihedralEvenOddConnSet k⟩

/-- Pulling `dihedralEvenOddConnSet k` back to the rotation subgroup
`TauCeti.dihedralRotations (4 * k + 2)` yields a perfect code on the cyclic rotation subgroup. -/
theorem isPerfectCode_preimage_dihedralRotations (k : ℕ) :
    (cayleySumGraph
      ((Subtype.val : TauCeti.dihedralRotations (4 * k + 2) → DihedralGroup (4 * k + 2)) ⁻¹'
        dihedralEvenOddConnSet k)).IsPerfectCode
      (((Subgroup.zpowers (DihedralGroup.r ((2 * k + 1 : ℕ) : ZMod (4 * k + 2)))).subgroupOf
        (TauCeti.dihedralRotations (4 * k + 2)) :
          Subgroup (TauCeti.dihedralRotations (4 * k + 2))) :
        Set (TauCeti.dihedralRotations (4 * k + 2))) :=
  isPerfectCode_cayleySumGraph_preimage_subtypeVal
    (Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations _))
    (isNormalSubset_dihedralEvenOddConnSet k) (isPerfectCode_dihedralEvenOddConnSet k)

/-- Subgroup consequence on `TauCeti.dihedralRotations (4 * k + 2)`: the order-`2` rotation
subgroup remains a subgroup perfect code inside the cyclic rotation subgroup. -/
theorem isSubgroupPerfectCode_subgroupOf_dihedralRotations (k : ℕ) :
    IsSubgroupPerfectCode
      ((Subgroup.zpowers (DihedralGroup.r ((2 * k + 1 : ℕ) : ZMod (4 * k + 2)))).subgroupOf
        (TauCeti.dihedralRotations (4 * k + 2))) :=
  (isSubgroupPerfectCode_zpowers_dihedral_halfTurn k).subgroupOf
    (Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations _))

/-- At `k = 1` (`DihedralGroup 6` of order `12`), `dihedralEvenOddConnSet 1` equals
`{a, a ^ 5, a * b, a ^ 3 * b, a ^ 5 * b}` for `a = DihedralGroup.r 1` and `b = DihedralGroup.sr 0`.
-/
theorem dihedralEvenOddConnSet_one_eq :
    dihedralEvenOddConnSet 1 =
      {DihedralGroup.r 1, (DihedralGroup.r 1) ^ 5, DihedralGroup.r 1 * DihedralGroup.sr 0,
        (DihedralGroup.r 1) ^ 3 * DihedralGroup.sr 0,
        (DihedralGroup.r 1) ^ 5 * DihedralGroup.sr 0} := by
  ext (u | u)
  · rw [r_mem_dihedralEvenOddConnSet_iff]; fin_cases u <;> decide
  · rw [sr_mem_dihedralEvenOddConnSet_iff]; fin_cases u <;> decide

private lemma isSquareFreeSubset_dihedralEvenOddConnSet_one :
    IsSquareFreeSubset (dihedralEvenOddConnSet 1) := by
  rw [isSquareFreeSubset_iff_forall_ne_sq]; intro x hx y
  rw [dihedralEvenOddConnSet_one_eq] at hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases y with v | v <;> fin_cases v <;> rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Computable adjacency decision procedure on `cayleySumGraph (dihedralEvenOddConnSet k)`. -/
instance decidableRel_cayleySumGraph_dihedralEvenOddConnSet (k : ℕ) :
    DecidableRel (cayleySumGraph (dihedralEvenOddConnSet k)).Adj := fun g h ↦
  match hx : g * h with
  | DihedralGroup.r u =>
      decidable_of_iff
        (g ≠ h ∧ ((1 ≤ u.val ∧ u.val ≤ k) ∨ (3 * k + 2 ≤ u.val ∧ u.val ≤ 4 * k + 1)))
        (by rw [cayleySumGraph_adj_of_isNormalSubset (isNormalSubset_dihedralEvenOddConnSet k),
              hx, r_mem_dihedralEvenOddConnSet_iff])
  | DihedralGroup.sr u =>
      decidable_of_iff (g ≠ h ∧ u.val % 2 = 1)
        (by rw [cayleySumGraph_adj_of_isNormalSubset (isNormalSubset_dihedralEvenOddConnSet k),
              hx, sr_mem_dihedralEvenOddConnSet_iff])

/-- The Cayley sum graph $\mathrm{CS}(D_{12}, \{a, a^5, ab, a^3b, a^5b\})$ at `k = 1` is
`5`-regular. -/
theorem isRegularOfDegree_five_cayleySumGraph_dihedralEvenOddConnSet_one :
    (cayleySumGraph (dihedralEvenOddConnSet 1)).IsRegularOfDegree 5 := by
  have hreg := isRegularOfDegree_cayleySumGraph_of_isSquareFreeSubset
    (isNormalSubset_dihedralEvenOddConnSet 1) isSquareFreeSubset_dihedralEvenOddConnSet_one
  have hcard : Nat.card (dihedralEvenOddConnSet 1) = 5 := by
    let S : Finset (DihedralGroup 6) :=
      {DihedralGroup.r 1, (DihedralGroup.r 1) ^ 5, DihedralGroup.r 1 * DihedralGroup.sr 0,
        (DihedralGroup.r 1) ^ 3 * DihedralGroup.sr 0, (DihedralGroup.r 1) ^ 5 * DihedralGroup.sr 0}
    have hfin : dihedralEvenOddConnSet 1 = (S : Set (DihedralGroup 6)) := by
      rw [dihedralEvenOddConnSet_one_eq]; simp [S]
    rw [hfin, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide
  rwa [hcard] at hreg

/-- Generator `a = DihedralGroup.r 1` inside `TauCeti.dihedralRotations 6`. -/
def dihedralRotationSixGen : TauCeti.dihedralRotations 6 :=
  ⟨DihedralGroup.r 1, TauCeti.r_mem_dihedralRotations 1⟩

theorem dihedralRotationSixGen_def :
    dihedralRotationSixGen = ⟨DihedralGroup.r 1, TauCeti.r_mem_dihedralRotations 1⟩ := rfl

@[simp]
theorem coe_dihedralRotationSixGen :
    (dihedralRotationSixGen : DihedralGroup 6) = DihedralGroup.r 1 := rfl

/-- Pulling `dihedralEvenOddConnSet 1` back to `TauCeti.dihedralRotations 6` yields `{a, a ^ 5}`. -/
theorem preimage_dihedralRotations_dihedralEvenOddConnSet_one_eq :
    ((Subtype.val : TauCeti.dihedralRotations 6 → DihedralGroup 6) ⁻¹'
      dihedralEvenOddConnSet 1) = {dihedralRotationSixGen, dihedralRotationSixGen ^ 5} := by
  ext ⟨x, hx⟩; obtain ⟨u, rfl⟩ := TauCeti.mem_dihedralRotations_iff.mp hx
  change DihedralGroup.r u ∈ dihedralEvenOddConnSet 1 ↔
    (⟨DihedralGroup.r u, hx⟩ : TauCeti.dihedralRotations 6) = dihedralRotationSixGen ∨
      (⟨DihedralGroup.r u, hx⟩ : TauCeti.dihedralRotations 6) = dihedralRotationSixGen ^ 5
  rw [r_mem_dihedralEvenOddConnSet_iff, Subtype.ext_iff, Subtype.ext_iff, Subgroup.coe_mk,
    Subgroup.coe_pow, coe_dihedralRotationSixGen]
  fin_cases u <;> decide

/-- Carrier of `(Subgroup.zpowers (DihedralGroup.r 3)).subgroupOf (TauCeti.dihedralRotations 6)`
equals `{1, a ^ 3}`. -/
theorem coe_subgroupOf_dihedralRotations_six_eq :
    (((Subgroup.zpowers (DihedralGroup.r ((2 * 1 + 1 : ℕ) : ZMod 6))).subgroupOf
      (TauCeti.dihedralRotations 6) : Subgroup (TauCeti.dihedralRotations 6)) :
        Set (TauCeti.dihedralRotations 6)) = {1, dihedralRotationSixGen ^ 3} := by
  ext ⟨x, hx⟩; obtain ⟨u, rfl⟩ := TauCeti.mem_dihedralRotations_iff.mp hx
  change DihedralGroup.r u ∈ Subgroup.zpowers (DihedralGroup.r ((2 * 1 + 1 : ℕ) : ZMod 6)) ↔
    (⟨DihedralGroup.r u, hx⟩ : TauCeti.dihedralRotations 6) = 1 ∨
      (⟨DihedralGroup.r u, hx⟩ : TauCeti.dihedralRotations 6) = dihedralRotationSixGen ^ 3
  rw [mem_zpowers_dihedral_halfTurn_iff 1, Subtype.ext_iff, Subtype.ext_iff, Subgroup.coe_mk,
    Subgroup.coe_one, Subgroup.coe_pow, coe_dihedralRotationSixGen]
  fin_cases u <;> decide

/-- Explicit graph isomorphism between the restricted Cayley sum graph
$\mathrm{CS}(\langle a \rangle, \{a, a^5\})$ on `TauCeti.dihedralRotations 6` and the `6`-cycle
`SimpleGraph.cycleGraph 6`, traversing vertices in the cycle order `1, a, a^4, a^3, a^2, a^5`. -/
def cayleySumGraphDihedralRotationsSixIsoCycleSix :
    cayleySumGraph
      ((Subtype.val : TauCeti.dihedralRotations 6 → DihedralGroup 6) ⁻¹'
        dihedralEvenOddConnSet 1) ≃g SimpleGraph.cycleGraph 6 where
  toEquiv :=
    (TauCeti.dihedralRotationsMulEquiv 6).toEquiv.trans
      ((Multiplicative.toAdd (α := ZMod 6)).trans
        ((ZMod.finEquiv 6).toEquiv.trans (Equiv.swap (2 : Fin 6) (4 : Fin 6))))
  map_rel_iff' {x y} := by
    have hX := (isNormalSubset_dihedralEvenOddConnSet 1).preimage_subtypeVal
      (TauCeti.dihedralRotations 6)
    obtain ⟨u, hu⟩ := TauCeti.mem_dihedralRotations_iff.mp x.2
    obtain ⟨v, hv⟩ := TauCeti.mem_dihedralRotations_iff.mp y.2
    have hx : x = ⟨DihedralGroup.r u, TauCeti.r_mem_dihedralRotations u⟩ := Subtype.ext hu
    have hy : y = ⟨DihedralGroup.r v, TauCeti.r_mem_dihedralRotations v⟩ := Subtype.ext hv
    subst hx hy
    change (SimpleGraph.cycleGraph 6).Adj
        (Equiv.swap (2 : Fin 6) (4 : Fin 6) (ZMod.finEquiv 6
          ((Multiplicative.toAdd (α := ZMod 6))
            (TauCeti.dihedralRotationsMulEquiv 6
              ⟨DihedralGroup.r u, TauCeti.r_mem_dihedralRotations u⟩))))
        (Equiv.swap (2 : Fin 6) (4 : Fin 6) (ZMod.finEquiv 6
          ((Multiplicative.toAdd (α := ZMod 6))
            (TauCeti.dihedralRotationsMulEquiv 6
              ⟨DihedralGroup.r v, TauCeti.r_mem_dihedralRotations v⟩)))) ↔ _
    rw [TauCeti.dihedralRotationsMulEquiv_r, TauCeti.dihedralRotationsMulEquiv_r,
      cayleySumGraph_adj_of_isNormalSubset hX]
    change (SimpleGraph.cycleGraph 6).Adj
        (Equiv.swap (2 : Fin 6) (4 : Fin 6) (ZMod.finEquiv 6 u))
        (Equiv.swap (2 : Fin 6) (4 : Fin 6) (ZMod.finEquiv 6 v)) ↔
      (⟨DihedralGroup.r u, TauCeti.r_mem_dihedralRotations u⟩ : TauCeti.dihedralRotations 6) ≠
          ⟨DihedralGroup.r v, TauCeti.r_mem_dihedralRotations v⟩ ∧
        DihedralGroup.r (u + v) ∈ dihedralEvenOddConnSet 1
    rw [SimpleGraph.cycleGraph_adj, ne_eq, Subtype.ext_iff, DihedralGroup.r.injEq,
      r_mem_dihedralEvenOddConnSet_iff]
    revert u v; decide

@[simp]
theorem cayleySumGraphDihedralRotationsSixIsoCycleSix_apply_r (u : ZMod 6) :
    cayleySumGraphDihedralRotationsSixIsoCycleSix
        ⟨DihedralGroup.r u, TauCeti.r_mem_dihedralRotations u⟩ =
      Equiv.swap (2 : Fin 6) (4 : Fin 6) (ZMod.finEquiv 6 u) := by
  change Equiv.swap (2 : Fin 6) (4 : Fin 6) (ZMod.finEquiv 6
    ((Multiplicative.toAdd (α := ZMod 6))
      (TauCeti.dihedralRotationsMulEquiv 6
        ⟨DihedralGroup.r u, TauCeti.r_mem_dihedralRotations u⟩))) = _
  rw [TauCeti.dihedralRotationsMulEquiv_r]; rfl

/-- Under `cayleySumGraphDihedralRotationsSixIsoCycleSix`, the subgroup `{1, a ^ 3}` of
`TauCeti.dihedralRotations 6` maps onto the antipodal perfect code `{0, 3}` of
`SimpleGraph.cycleGraph 6`. -/
theorem image_cayleySumGraphDihedralRotationsSixIsoCycleSix_antipodal :
    cayleySumGraphDihedralRotationsSixIsoCycleSix ''
        ({1, dihedralRotationSixGen ^ 3} : Set (TauCeti.dihedralRotations 6)) =
      ({0, 3} : Set (Fin 6)) := by
  have h1 : (1 : TauCeti.dihedralRotations 6) =
      ⟨DihedralGroup.r 0, TauCeti.r_mem_dihedralRotations 0⟩ := Subtype.ext rfl
  have ha3 : dihedralRotationSixGen ^ 3 =
      ⟨DihedralGroup.r 3, TauCeti.r_mem_dihedralRotations 3⟩ := Subtype.ext (by decide)
  rw [Set.image_pair, h1, ha3, cayleySumGraphDihedralRotationsSixIsoCycleSix_apply_r,
    cayleySumGraphDihedralRotationsSixIsoCycleSix_apply_r]
  ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; fin_cases w <;> decide

/-- `{1, a ^ 3}` is a perfect code in the restricted Cayley sum graph on
`TauCeti.dihedralRotations 6`. -/
theorem isPerfectCode_dihedralRotations_six_pair :
    (cayleySumGraph
      ((Subtype.val : TauCeti.dihedralRotations 6 → DihedralGroup 6) ⁻¹'
        dihedralEvenOddConnSet 1)).IsPerfectCode
      ({1, dihedralRotationSixGen ^ 3} : Set (TauCeti.dihedralRotations 6)) := by
  rw [← coe_subgroupOf_dihedralRotations_six_eq]; exact isPerfectCode_preimage_dihedralRotations 1

end DihedralExample

/-! ### 3. Normal Subgroup Characterization, Sharp Repair, and Commutative Groups -/

section NormalSubgroupCharacterization

variable {G : Type*} [Group G]

private lemma mem_center_iff_forall_conj_eq {z : G} :
    z ∈ Subgroup.center G ↔ ∀ g : G, g⁻¹ * z * g = z := by
  rw [Subgroup.mem_center_iff]
  exact forall_congr' fun g ↦ ⟨fun h ↦ by rw [mul_assoc, ← h, inv_mul_cancel_left],
    fun h ↦ by simpa [mul_assoc] using congrArg (g * ·) h.symm⟩

/-- **Sharp characterization of normal subgroup perfect codes**: for an arbitrary (possibly
infinite) group `G` and normal subgroup `H`, `H` is a subgroup perfect code of `G` if and only if
every left coset `x • H` contains an element `x * h` (`h ∈ H`) centralized by the coset stabilizer
`{g : G | x⁻¹ * g⁻¹ * x * g ∈ H}`. -/
theorem isSubgroupPerfectCode_normal_iff {H : Subgroup G} [hN : H.Normal] :
    IsSubgroupPerfectCode H ↔
      ∀ x : G, ∃ h ∈ H, ∀ g : G, x⁻¹ * g⁻¹ * x * g ∈ H → g⁻¹ * (x * h) * g = x * h := by
  rw [isSubgroupPerfectCode_iff_exists_isNormalSubset_isComplement]
  refine ⟨fun ⟨X, hX, hC⟩ x ↦ ?_, fun hstab ↦ ?_⟩
  · have hT : IsNormalSubset (X ∪ {1}) := hX.union isNormalSubset_singleton_one
    obtain ⟨_, ⟨⟨h, hhH, rfl⟩, hyT⟩, huniq⟩ :=
      (isComplement_iff_forall_existsUnique_leftCoset.mp hC) x
    dsimp only [smul_eq_mul] at hyT huniq
    refine ⟨h, hhH, fun g hcomm ↦ ?_⟩
    have hconj_coset : g⁻¹ * (x * h) * g ∈ x • (H : Set G) := by
      refine ⟨(x⁻¹ * g⁻¹ * x * g) * (g⁻¹ * h * g),
        mul_mem hcomm (by simpa using hN.conj_mem h hhH g⁻¹), ?_⟩
      change x * ((x⁻¹ * g⁻¹ * x * g) * (g⁻¹ * h * g)) = g⁻¹ * (x * h) * g
      group
    exact huniq (g⁻¹ * (x * h) * g) ⟨hconj_coset, hT g (x * h) hyT⟩
  · classical
    let r : G ⧸ H → G ⧸ H → Prop := fun q₁ q₂ ↦
      ∃ g : G, ((g⁻¹ : G) : G ⧸ H) * q₁ * (g : G ⧸ H) = q₂
    let s : Setoid (G ⧸ H) :=
      ⟨r, ⟨fun q ↦ ⟨1, by simp⟩,
        fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg]; simp [mul_assoc]⟩,
        fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ ⟨g₁ * g₂, by rw [← hg₂, ← hg₁]; simp [mul_assoc]⟩⟩⟩
    let Orb := Quotient s
    let orbOf : G ⧸ H → Orb := Quotient.mk s
    have hgood : ∀ q : G ⧸ H, ∃ y : G, (y : G ⧸ H) = q ∧
        ∀ g : G, ((g⁻¹ * y * g : G) : G ⧸ H) = q → g⁻¹ * y * g = y := fun q ↦ by
      induction q using QuotientGroup.induction_on with
      | H x =>
        obtain ⟨h, hhH, hhstab⟩ := hstab x
        have hyq : ((x * h : G) : G ⧸ H) = (x : G ⧸ H) := by
          rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff h).mpr hhH, mul_one]
        refine ⟨x * h, hyq, fun g hgeq ↦ hhstab g ((QuotientGroup.eq_one_iff _).mp ?_)⟩
        calc (((x⁻¹ * g⁻¹ * x * g : G) : G ⧸ H))
          _ = ((x : G ⧸ H))⁻¹ * (((g⁻¹ * (x * h) * g : G) : G ⧸ H)) := by
                simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv,
                  (QuotientGroup.eq_one_iff h).mpr hhH, one_mul, mul_assoc]
          _ = 1 := by rw [hgeq, inv_mul_cancel]
    let yOrb : Orb → G := fun o ↦
      if o = orbOf 1 then 1 else (hgood (Quotient.out o)).choose
    have hyOrb_orb : ∀ o : Orb, orbOf (yOrb o : G ⧸ H) = o := fun o ↦ by
      dsimp only [yOrb]; split_ifs with ho
      · rw [ho, QuotientGroup.mk_one]
      · rw [(hgood (Quotient.out o)).choose_spec.1]
        exact Quotient.out_eq o
    have hyOrb_stab : ∀ o : Orb, ∀ g : G,
        ((g⁻¹ * yOrb o * g : G) : G ⧸ H) = (yOrb o : G ⧸ H) → g⁻¹ * yOrb o * g = yOrb o := by
      intro o g hgeq; dsimp only [yOrb] at hgeq ⊢; split_ifs at hgeq ⊢ with ho
      · group
      · exact (hgood (Quotient.out o)).choose_spec.2 g
          (hgeq.trans (hgood (Quotient.out o)).choose_spec.1)
    let T : Set G := {z : G | ∃ o : Orb, ∃ g : G, z = g⁻¹ * yOrb o * g}
    have h1T : (1 : G) ∈ T := ⟨orbOf 1, 1, by simp [yOrb]⟩
    have hT_norm : IsNormalSubset T := by
      rw [isNormalSubset_iff]; rintro k _ ⟨o, g, rfl⟩; exact ⟨o, g * k, by group⟩
    have hT_comp : Subgroup.IsComplement T (H : Set G) := by
      rw [isComplement_iff_forall_quotient_existsUnique]
      intro q
      obtain ⟨g₀, hg₀⟩ := Quotient.exact (hyOrb_orb (orbOf q))
      refine ⟨g₀⁻¹ * yOrb (orbOf q) * g₀, ⟨⟨orbOf q, g₀, rfl⟩, by simpa [mul_assoc] using hg₀⟩, ?_⟩
      rintro _ ⟨⟨o', g', rfl⟩, hq'⟩
      have ho' : o' = orbOf q := by
        calc o' = orbOf (yOrb o' : G ⧸ H) := (hyOrb_orb o').symm
          _ = orbOf q := by
                rw [← hq']
                exact Quotient.sound ⟨g', by simp [mul_assoc]⟩
      subst ho'
      have heqQ : ((g'⁻¹ * yOrb (orbOf q) * g' : G) : G ⧸ H) =
          ((g₀⁻¹ * yOrb (orbOf q) * g₀ : G) : G ⧸ H) := by
        rw [hq']; simpa [mul_assoc] using hg₀.symm
      have hstab_eq : (((g' * g₀⁻¹)⁻¹ * yOrb (orbOf q) * (g' * g₀⁻¹) : G) : G ⧸ H) =
          (yOrb (orbOf q) : G ⧸ H) := by
        calc (((g' * g₀⁻¹)⁻¹ * yOrb (orbOf q) * (g' * g₀⁻¹) : G) : G ⧸ H)
          _ = (g₀ : G ⧸ H) * ((g'⁻¹ * yOrb (orbOf q) * g' : G) : G ⧸ H) *
                ((g₀⁻¹ : G) : G ⧸ H) := by simp [mul_assoc]
          _ = (yOrb (orbOf q) : G ⧸ H) := by rw [heqQ]; simp [mul_assoc]
      have hfix := hyOrb_stab (orbOf q) (g' * g₀⁻¹) hstab_eq
      calc g'⁻¹ * yOrb (orbOf q) * g'
        _ = g₀⁻¹ * ((g' * g₀⁻¹)⁻¹ * yOrb (orbOf q) * (g' * g₀⁻¹)) * g₀ := by group
        _ = g₀⁻¹ * yOrb (orbOf q) * g₀ := by rw [hfix]
    refine ⟨T \ {1}, hT_norm.erase_one, ?_⟩
    rwa [Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr h1T)]

/-- **Central-coset necessity for normal subgroup perfect codes**: if `H` is a normal subgroup
perfect code of `G`, then every `x : G` satisfying `∀ g : G, x⁻¹ * g⁻¹ * x * g ∈ H` admits `h ∈ H`
such that `x * h ∈ Subgroup.center G`. -/
theorem exists_mul_mem_center_of_isSubgroupPerfectCode {H : Subgroup G} [H.Normal]
    (hSPC : IsSubgroupPerfectCode H) (x : G) (hx : ∀ g : G, x⁻¹ * g⁻¹ * x * g ∈ H) :
    ∃ h ∈ H, x * h ∈ Subgroup.center G := by
  obtain ⟨h, hhH, hstab⟩ := (isSubgroupPerfectCode_normal_iff.mp hSPC) x
  exact ⟨h, hhH, mem_center_iff_forall_conj_eq.mpr fun g ↦ hstab g (hx g)⟩

/-- **Abelian-quotient characterization of normal subgroup perfect codes**: when `commutator G ≤ H`
(so `G ⧸ H` is abelian and `H` is automatically normal), `H` is a subgroup perfect code of `G` if
and only if every `x : G` with `[x, G] ⊆ H` satisfies `x * h ∈ Subgroup.center G` for some
`h ∈ H`. -/
theorem isSubgroupPerfectCode_normal_iff_of_commutator_le {H : Subgroup G}
    (hcomm : _root_.commutator G ≤ H) :
    IsSubgroupPerfectCode H ↔
      ∀ x : G, (∀ g : G, x⁻¹ * g⁻¹ * x * g ∈ H) → ∃ h ∈ H, x * h ∈ Subgroup.center G := by
  let _ : H.Normal := Subgroup.Normal.of_commutator_le G hcomm
  have hall : ∀ x g : G, x⁻¹ * g⁻¹ * x * g ∈ H := fun x g ↦ by
    have hm := Subgroup.commutator_mem_commutator (Subgroup.mem_top x⁻¹) (Subgroup.mem_top g⁻¹)
    simpa [commutatorElement_def, mul_assoc] using hcomm hm
  refine ⟨fun hSPC x hx ↦ exists_mul_mem_center_of_isSubgroupPerfectCode hSPC x hx, fun h ↦ ?_⟩
  rw [isSubgroupPerfectCode_normal_iff]
  intro x
  obtain ⟨h₀, hh₀, hz⟩ := h x (hall x)
  exact ⟨h₀, hh₀, fun g _ ↦ mem_center_iff_forall_conj_eq.mp hz g⟩

/-- Every subgroup of a commutative group is a subgroup perfect code. -/
theorem isSubgroupPerfectCode_of_commGroup {A : Type*} [CommGroup A] (H : Subgroup A) :
    IsSubgroupPerfectCode H := by
  rw [isSubgroupPerfectCode_normal_iff]
  exact fun x ↦ ⟨1, one_mem H, fun g _ ↦ by simp [mul_comm, mul_left_comm]⟩

end NormalSubgroupCharacterization

/-! ### 4. Coset Obstructions, Sharp Negated Criteria, and the $S_4 / V_4$ Counterexample -/

section CosetObstructionAndCounterexample

variable {G : Type*} [Group G]

private lemma forall_conj_mem_leftCoset_iff {H : Subgroup G} [hN : H.Normal] {x g : G} :
    (∀ z ∈ x • (H : Set G), g⁻¹ * z * g ∈ x • (H : Set G)) ↔ x⁻¹ * g⁻¹ * x * g ∈ H := by
  refine ⟨fun h ↦ ?_, fun hcomm ↦ ?_⟩
  · rcases h x ⟨1, one_mem H, mul_one x⟩ with ⟨k, hk, hEq⟩
    dsimp only [smul_eq_mul] at hEq
    have hk' : x⁻¹ * g⁻¹ * x * g = k :=
      mul_left_cancel (a := x) (by
        calc x * (x⁻¹ * g⁻¹ * x * g) = g⁻¹ * x * g := by group
          _ = x * k := hEq.symm)
    exact hk' ▸ hk
  · rintro _ ⟨k, hk, rfl⟩
    dsimp only [smul_eq_mul]
    refine ⟨(x⁻¹ * g⁻¹ * x * g) * (g⁻¹ * k * g),
      mul_mem hcomm (by simpa using hN.conj_mem k hk g⁻¹), ?_⟩
    change x * ((x⁻¹ * g⁻¹ * x * g) * (g⁻¹ * k * g)) = g⁻¹ * (x * k) * g
    group

/-- **Coset obstruction sufficiency**: if a normal subgroup `H` has a conjugation-invariant left
coset `x • H` disjoint from `Subgroup.center G`, then `H` is not a subgroup perfect code of `G`. -/
theorem not_isSubgroupPerfectCode_of_conjInvariant_leftCoset_disjoint_center {H : Subgroup G}
    [H.Normal] {x : G}
    (hconj : ∀ g : G, (fun z ↦ g⁻¹ * z * g) '' (x • (H : Set G)) = x • (H : Set G))
    (hdisj : Disjoint (x • (H : Set G)) (Subgroup.center G)) :
    ¬ IsSubgroupPerfectCode H := by
  intro hSPC
  have hx : ∀ g : G, x⁻¹ * g⁻¹ * x * g ∈ H := fun g ↦
    forall_conj_mem_leftCoset_iff.mp fun z hz ↦ by rw [← hconj g]; exact ⟨z, hz, rfl⟩
  obtain ⟨h, hhH, hz⟩ := exists_mul_mem_center_of_isSubgroupPerfectCode hSPC x hx
  exact Set.disjoint_left.mp hdisj ⟨h, hhH, rfl⟩ hz

/-- Commutator-coset form of `not_isSubgroupPerfectCode_of_conjInvariant_leftCoset_disjoint_center`:
if `[x, G] ⊆ H` and `x • H` is disjoint from `Subgroup.center G`, then `H` is not a subgroup
perfect code of `G`. -/
theorem not_isSubgroupPerfectCode_of_commutator_mem_disjoint_center {H : Subgroup G} [H.Normal]
    {x : G} (hx : ∀ g : G, x⁻¹ * g⁻¹ * x * g ∈ H)
    (hdisj : Disjoint (x • (H : Set G)) (Subgroup.center G)) :
    ¬ IsSubgroupPerfectCode H := by
  intro hSPC
  obtain ⟨h, hhH, hz⟩ := exists_mul_mem_center_of_isSubgroupPerfectCode hSPC x hx
  exact Set.disjoint_left.mp hdisj ⟨h, hhH, rfl⟩ hz

/-- **Sharp negated commutator criterion**: a normal subgroup `H` of an arbitrary group `G` fails
to be a subgroup perfect code if and only if there exists `x ∉ H` such that for every `h ∈ H`, some
`g : G` satisfies `x⁻¹ * g⁻¹ * x * g ∈ H` and `g⁻¹ * (x * h) * g ≠ x * h`. -/
theorem not_isSubgroupPerfectCode_normal_iff_commutator {H : Subgroup G} [H.Normal] :
    ¬ IsSubgroupPerfectCode H ↔
      ∃ x : G, x ∉ H ∧ ∀ h ∈ H, ∃ g : G, x⁻¹ * g⁻¹ * x * g ∈ H ∧ g⁻¹ * (x * h) * g ≠ x * h := by
  rw [isSubgroupPerfectCode_normal_iff]
  push Not
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, fun hxH ↦ ?_, hx⟩, fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩⟩
  obtain ⟨g, -, hne⟩ := hx x⁻¹ (inv_mem hxH)
  exact hne (by simp)

/-- **Sharp negated coset criterion**: a normal subgroup `H` of an arbitrary group `G` fails to be
a subgroup perfect code if and only if some non-trivial left coset `x • H` (`x ∉ H`) has no element
fixed by all coset-stabilizing conjugations. -/
theorem not_isSubgroupPerfectCode_normal_iff {H : Subgroup G} [H.Normal] :
    ¬ IsSubgroupPerfectCode H ↔
      ∃ x : G, x ∉ H ∧ ∀ y ∈ x • (H : Set G), ∃ g : G,
        (∀ z ∈ x • (H : Set G), g⁻¹ * z * g ∈ x • (H : Set G)) ∧ g⁻¹ * y * g ≠ y := by
  rw [not_isSubgroupPerfectCode_normal_iff_commutator]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ⟨fun hx y hy ↦ ?_, fun hy h hhH ↦ ?_⟩
  · rcases hy with ⟨h, hhH, rfl⟩; dsimp only [smul_eq_mul]
    obtain ⟨g, hcomm, hne⟩ := hx h hhH
    exact ⟨g, forall_conj_mem_leftCoset_iff.mpr hcomm, hne⟩
  · obtain ⟨g, hcoset, hne⟩ := hy (x * h) ⟨h, hhH, rfl⟩
    exact ⟨g, forall_conj_mem_leftCoset_iff.mp hcoset, hne⟩

/-- **Abelian-quotient negated coset criterion**: when `commutator G ≤ H`, `H` fails to be a
subgroup perfect code of `G` if and only if some conjugation-invariant left coset `x • H` is
disjoint from `Subgroup.center G`. -/
theorem not_isSubgroupPerfectCode_normal_iff_of_commutator_le {H : Subgroup G}
    (hcomm : _root_.commutator G ≤ H) :
    ¬ IsSubgroupPerfectCode H ↔
      ∃ x : G,
        (∀ g : G, (fun z ↦ g⁻¹ * z * g) '' (x • (H : Set G)) = x • (H : Set G)) ∧
          Disjoint (x • (H : Set G)) (Subgroup.center G) := by
  let _ : H.Normal := Subgroup.Normal.of_commutator_le G hcomm
  refine ⟨fun hnot ↦ ?_, fun ⟨x, hconj, hdisj⟩ ↦
    not_isSubgroupPerfectCode_of_conjInvariant_leftCoset_disjoint_center hconj hdisj⟩
  rw [isSubgroupPerfectCode_normal_iff_of_commutator_le hcomm] at hnot
  push Not at hnot
  obtain ⟨x, _, hnot_center⟩ := hnot
  have hall : ∀ a g : G, a⁻¹ * g⁻¹ * a * g ∈ H := fun a g ↦ by
    have hm := Subgroup.commutator_mem_commutator (Subgroup.mem_top a⁻¹) (Subgroup.mem_top g⁻¹)
    simpa [commutatorElement_def, mul_assoc] using hcomm hm
  refine ⟨x, fun g ↦ Set.Subset.antisymm ?_ ?_, Set.disjoint_left.mpr ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact forall_conj_mem_leftCoset_iff.mpr (hall x g) z hz
  · intro z hz
    refine ⟨g * z * g⁻¹, ?_, by group⟩
    simpa using forall_conj_mem_leftCoset_iff.mpr (hall x g⁻¹) z hz
  · rintro _ ⟨h, hhH, rfl⟩ hz
    exact hnot_center h hhH hz

/-- The normal Klein four-subgroup $V_4$ of `Equiv.Perm (Fin 4)` consisting of `1` and the three
double transpositions. -/
def permFinFourKleinFour : Subgroup (Equiv.Perm (Fin 4)) where
  carrier :=
    {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
      Equiv.swap 0 3 * Equiv.swap 1 2}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> decide

theorem permFinFourKleinFour_def :
    (permFinFourKleinFour : Set (Equiv.Perm (Fin 4))) =
      {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
        Equiv.swap 0 3 * Equiv.swap 1 2} := rfl

@[simp, grind =]
theorem mem_permFinFourKleinFour_iff {x : Equiv.Perm (Fin 4)} :
    x ∈ permFinFourKleinFour ↔
      x = 1 ∨ x = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
        x = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ x = Equiv.swap 0 3 * Equiv.swap 1 2 := Iff.rfl

/-- `permFinFourKleinFour` ($V_4$) is a normal subgroup of `Equiv.Perm (Fin 4)` ($S_4$). -/
instance permFinFourKleinFour_normal : permFinFourKleinFour.Normal where
  conj_mem n hn g := by
    rw [mem_permFinFourKleinFour_iff] at hn ⊢
    rcases hn with rfl | rfl | rfl | rfl
    · left; group
    · revert g; decide
    · revert g; decide
    · revert g; decide

/-- In $S_4$, every element `x` satisfying `[x, S_4] ⊆ V_4` already belongs to $V_4$ (since
$Z(S_4 / V_4) = Z(S_3) = 1$). -/
theorem mem_permFinFourKleinFour_of_forall_commutator_mem {x : Equiv.Perm (Fin 4)}
    (hx : ∀ g : Equiv.Perm (Fin 4), x⁻¹ * g⁻¹ * x * g ∈ permFinFourKleinFour) :
    x ∈ permFinFourKleinFour := by
  have h01 := hx (Equiv.swap 0 1)
  have h12 := hx (Equiv.swap 1 2)
  clear hx
  rw [mem_permFinFourKleinFour_iff] at h01 h12 ⊢
  revert x h01 h12
  decide

/-- `permFinFourKleinFour` satisfies the paper's central-coset condition: every `x ∈ S_4` with
`[x, S_4] ⊆ V_4` admits `h ∈ V_4` (`h = x⁻¹`) such that `x * h ∈ Z(S_4)`. -/
theorem permFinFourKleinFour_forall_commutator_exists_mul_mem_center (x : Equiv.Perm (Fin 4))
    (hx : ∀ g : Equiv.Perm (Fin 4), x⁻¹ * g⁻¹ * x * g ∈ permFinFourKleinFour) :
    ∃ h ∈ permFinFourKleinFour, x * h ∈ Subgroup.center (Equiv.Perm (Fin 4)) := by
  have hxV : x ∈ permFinFourKleinFour := mem_permFinFourKleinFour_of_forall_commutator_mem hx
  exact ⟨x⁻¹, inv_mem hxV, by simp [one_mem]⟩

/-- No left coset `x • V_4` in $S_4$ is simultaneously conjugation-invariant and disjoint from
`Subgroup.center (Equiv.Perm (Fin 4))`. -/
theorem not_exists_conjInvariant_leftCoset_disjoint_center_permFinFourKleinFour :
    ¬ ∃ x : Equiv.Perm (Fin 4),
        (∀ g : Equiv.Perm (Fin 4),
          (fun z ↦ g⁻¹ * z * g) '' (x • (permFinFourKleinFour : Set (Equiv.Perm (Fin 4)))) =
            x • (permFinFourKleinFour : Set (Equiv.Perm (Fin 4)))) ∧
          Disjoint (x • (permFinFourKleinFour : Set (Equiv.Perm (Fin 4))))
            (Subgroup.center (Equiv.Perm (Fin 4))) := by
  rintro ⟨x, hconj, hdisj⟩
  have hx : ∀ g : Equiv.Perm (Fin 4), x⁻¹ * g⁻¹ * x * g ∈ permFinFourKleinFour := fun g ↦
    forall_conj_mem_leftCoset_iff.mp fun z hz ↦ by rw [← hconj g]; exact ⟨z, hz, rfl⟩
  have hxV : x ∈ permFinFourKleinFour := mem_permFinFourKleinFour_of_forall_commutator_mem hx
  exact Set.disjoint_left.mp hdisj ⟨x⁻¹, inv_mem hxV, mul_inv_cancel x⟩ (one_mem _)

/-- No element `x ∉ permFinFourKleinFour` of $S_4$ satisfies `[x, S_4] ⊆ V_4`. -/
theorem not_exists_notMem_commutator_mem_permFinFourKleinFour :
    ¬ ∃ x : Equiv.Perm (Fin 4), x ∉ permFinFourKleinFour ∧
        ∀ g : Equiv.Perm (Fin 4), x⁻¹ * g⁻¹ * x * g ∈ permFinFourKleinFour := by
  rintro ⟨x, hxnot, hx⟩
  exact hxnot (mem_permFinFourKleinFour_of_forall_commutator_mem hx)

/-- Despite satisfying the central-coset condition, `permFinFourKleinFour` ($V_4$) is not a
subgroup perfect code of `Equiv.Perm (Fin 4)` ($S_4$): in the coset `(swap 0 1) • V_4`, every
element is moved inside the coset either by `(0 2)(1 3) ∈ V_4` or by `swap 0 1`. -/
theorem not_isSubgroupPerfectCode_permFinFourKleinFour :
    ¬ IsSubgroupPerfectCode permFinFourKleinFour := by
  rw [not_isSubgroupPerfectCode_normal_iff_commutator]
  refine ⟨Equiv.swap 0 1, ?_, fun h hh ↦ ?_⟩
  · rw [mem_permFinFourKleinFour_iff]; decide
  · rw [mem_permFinFourKleinFour_iff] at hh
    rcases hh with rfl | rfl | rfl | rfl
    · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3,
        by rw [mem_permFinFourKleinFour_iff]; decide, by decide⟩
    · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3,
        by rw [mem_permFinFourKleinFour_iff]; decide, by decide⟩
    · exact ⟨Equiv.swap 0 1, by rw [mem_permFinFourKleinFour_iff]; decide, by decide⟩
    · exact ⟨Equiv.swap 0 1, by rw [mem_permFinFourKleinFour_iff]; decide, by decide⟩

/-- Combined counterexample on $G = S_4$ (`Equiv.Perm (Fin 4)`) and its normal Klein four-subgroup
$H = V_4$ (`permFinFourKleinFour`): $V_4$ is normal, satisfies `[x, S_4] ⊆ V_4 → ∃ h ∈ V_4, x * h ∈
Z(S_4)`, and has no conjugation-invariant left coset disjoint from $Z(S_4)$, yet is not a subgroup
perfect code of $S_4$. -/
theorem permFinFourKleinFour_counterexample :
    permFinFourKleinFour.Normal ∧
      (∀ x : Equiv.Perm (Fin 4),
        (∀ g : Equiv.Perm (Fin 4), x⁻¹ * g⁻¹ * x * g ∈ permFinFourKleinFour) →
          ∃ h ∈ permFinFourKleinFour, x * h ∈ Subgroup.center (Equiv.Perm (Fin 4))) ∧
      (¬ ∃ x : Equiv.Perm (Fin 4),
        (∀ g : Equiv.Perm (Fin 4),
          (fun z ↦ g⁻¹ * z * g) '' (x • (permFinFourKleinFour : Set (Equiv.Perm (Fin 4)))) =
            x • (permFinFourKleinFour : Set (Equiv.Perm (Fin 4)))) ∧
          Disjoint (x • (permFinFourKleinFour : Set (Equiv.Perm (Fin 4))))
            (Subgroup.center (Equiv.Perm (Fin 4)))) ∧
      ¬ IsSubgroupPerfectCode permFinFourKleinFour :=
  ⟨permFinFourKleinFour_normal,
    permFinFourKleinFour_forall_commutator_exists_mul_mem_center,
    not_exists_conjInvariant_leftCoset_disjoint_center_permFinFourKleinFour,
    not_isSubgroupPerfectCode_permFinFourKleinFour⟩

end CosetObstructionAndCounterexample

/-! ### 5. Quotient Subgroup Correspondence -/

section QuotientCorrespondence

variable {G : Type*} [Group G]

/-- **Quotient descent for subgroup perfect codes**: if `N` is a normal subgroup of `G` with
`N ≤ H` and `H` is a subgroup perfect code of `G` (even without assuming `H` normal), then
`H.map (QuotientGroup.mk' N)` is a subgroup perfect code of `G ⧸ N`. -/
theorem IsSubgroupPerfectCode.map_quotientMk' {N H : Subgroup G} [N.Normal] (hNH : N ≤ H)
    (hH : IsSubgroupPerfectCode H) :
    IsSubgroupPerfectCode (H.map (QuotientGroup.mk' N)) := by
  rw [isSubgroupPerfectCode_iff_exists_isNormalSubset_isComplement] at hH ⊢
  obtain ⟨X, hX, hC⟩ := hH
  let X₀ : Set G := X \ {1}
  have hX₀ : IsNormalSubset X₀ := hX.erase_one
  have h1X₀ : (1 : G) ∉ X₀ := fun h ↦ h.2 rfl
  have hC₀ : Subgroup.IsComplement (X₀ ∪ {1}) (H : Set G) := by
    simpa [X₀, Set.sdiff_union_self] using hC
  have hPC₀ : (cayleySumGraph X₀).IsPerfectCode (H : Set G) :=
    isPerfectCode_cayleySumGraph_of_isComplement_of_one_notMem hX₀ h1X₀ hC₀
  have hdisjH : ∀ x ∈ X₀, x ∉ H := fun x hx hxH ↦
    h1X₀ (Set.mem_singleton_iff.mp
      (inter_subset_singleton_one_of_isPerfectCode hPC₀ ⟨hxH, hx⟩) ▸ hx)
  refine ⟨((↑) : G → G ⧸ N) '' X₀, hX₀.image_quotientMk N, ?_⟩
  rw [isComplement_iff_forall_existsUnique_leftCoset]
  intro q
  induction q using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨_, ⟨⟨h, hhH, rfl⟩, hy⟩, huniq⟩ :=
      (isComplement_iff_forall_existsUnique_leftCoset.mp hC₀) g
    dsimp only [smul_eq_mul] at hy huniq
    have hyQ : ((g * h : G) : G ⧸ N) ∈ (((↑) : G → G ⧸ N) '' X₀) ∪ {1} :=
      hy.elim (fun hx₀ ↦ Or.inl ⟨g * h, hx₀, rfl⟩)
        (fun hy1 ↦ Or.inr (Set.mem_singleton_iff.mpr
          (by rw [Set.mem_singleton_iff.mp hy1, QuotientGroup.mk_one])))
    refine ⟨((g * h : G) : G ⧸ N),
      ⟨⟨(h : G ⧸ N), Subgroup.mem_map_of_mem _ hhH,
        (QuotientGroup.mk_mul N g h).symm⟩, hyQ⟩, ?_⟩
    rintro _ ⟨⟨qH, hqH, rfl⟩, hy'⟩
    dsimp only [smul_eq_mul] at hy' ⊢
    rcases Subgroup.mem_map.mp hqH with ⟨h', hh'H, rfl⟩
    have hmul : (g : G ⧸ N) * QuotientGroup.mk' N h' = ((g * h' : G) : G ⧸ N) :=
      (QuotientGroup.mk_mul N g h').symm
    rw [hmul] at hy' ⊢
    rcases hy' with ⟨x', hx'₀, hx'Eq⟩ | hy'1
    · rw [QuotientGroup.eq] at hx'Eq
      have hk : x' ∈ g • (H : Set G) := by
        refine ⟨h' * (x'⁻¹ * (g * h'))⁻¹, mul_mem hh'H (hNH (inv_mem hx'Eq)), ?_⟩
        change g * (h' * (x'⁻¹ * (g * h'))⁻¹) = x'
        group
      have hx'gh : x' = g * h := huniq x' ⟨hk, Or.inl hx'₀⟩
      calc ((g * h' : G) : G ⧸ N) = (x' : G ⧸ N) := (QuotientGroup.eq.mpr hx'Eq).symm
        _ = ((g * h : G) : G ⧸ N) := by rw [hx'gh]
    · have h1Eq : ((g * h' : G) : G ⧸ N) = 1 := Set.mem_singleton_iff.mp hy'1
      have hgh'N : g * h' ∈ N := (QuotientGroup.eq_one_iff (g * h')).mp h1Eq
      have hgH : g ∈ H := by
        simpa [mul_assoc] using mul_mem (hNH hgh'N) (inv_mem hh'H)
      rcases hy with hx₀ | hy1
      · exact False.elim (hdisjH (g * h) hx₀ (mul_mem hgH hhH))
      · rw [h1Eq, Set.mem_singleton_iff.mp hy1, QuotientGroup.mk_one]

/-- **Quotient lift for subgroup perfect codes**: if `N` is a normal subgroup of `G` with `N ≤ H`
such that `N` is a subgroup perfect code of `G` and `H.map (QuotientGroup.mk' N)` is a subgroup
perfect code of `G ⧸ N`, then `H` is a subgroup perfect code of `G` (valid for arbitrary finite or
infinite groups `G`, without requiring `H` to be normal). -/
theorem IsSubgroupPerfectCode.of_quotient {N H : Subgroup G} [N.Normal] (hNH : N ≤ H)
    (hN : IsSubgroupPerfectCode N) (hQ : IsSubgroupPerfectCode (H.map (QuotientGroup.mk' N))) :
    IsSubgroupPerfectCode H := by
  rw [isSubgroupPerfectCode_iff_exists_isNormalSubset_isComplement] at hN hQ ⊢
  obtain ⟨X_N, hXN, hCN⟩ := hN
  obtain ⟨X_Q, hXQ, hCQ⟩ := hQ
  let T_N : Set G := X_N ∪ {1}
  let T_Q : Set (G ⧸ N) := X_Q ∪ {1}
  let T_H : Set G := T_N ∩ ((↑) : G → G ⧸ N) ⁻¹' T_Q
  have h1TH : (1 : G) ∈ T_H :=
    ⟨Or.inr rfl, Or.inr (Set.mem_singleton_iff.mpr (QuotientGroup.mk_one N))⟩
  have hTH_norm : IsNormalSubset T_H :=
    (hXN.union isNormalSubset_singleton_one).inter
      ((hXQ.union isNormalSubset_singleton_one).preimage_quotientMk)
  have hTH_comp : Subgroup.IsComplement T_H (H : Set G) := by
    rw [isComplement_iff_forall_existsUnique_leftCoset]
    intro g
    obtain ⟨_, ⟨⟨qH, hqH, rfl⟩, hq₀TQ⟩, hQuniq⟩ :=
      (isComplement_iff_forall_existsUnique_leftCoset.mp hCQ) (g : G ⧸ N)
    dsimp only [smul_eq_mul] at hq₀TQ hQuniq
    rcases Subgroup.mem_map.mp hqH with ⟨h₁, hh₁H, rfl⟩
    obtain ⟨_, ⟨⟨n, hnN, rfl⟩, hyTN⟩, hNuniq⟩ :=
      (isComplement_iff_forall_existsUnique_leftCoset.mp hCN) (g * h₁)
    dsimp only [smul_eq_mul] at hyTN hNuniq
    have hyTQ : (((g * h₁ * n : G) : G ⧸ N)) ∈ T_Q := by
      have hmk : (((g * h₁ * n : G) : G ⧸ N)) = (g : G ⧸ N) * (h₁ : G ⧸ N) := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul,
          (QuotientGroup.eq_one_iff n).mpr hnN, mul_one]
      rwa [hmk]
    refine ⟨g * h₁ * n,
      ⟨⟨h₁ * n, mul_mem hh₁H (hNH hnN), by change g * (h₁ * n) = g * h₁ * n; group⟩,
        ⟨hyTN, hyTQ⟩⟩, ?_⟩
    rintro _ ⟨⟨k, hkH, rfl⟩, ⟨hy'TN, hy'TQ⟩⟩
    dsimp only [smul_eq_mul] at hy'TN hy'TQ ⊢
    have hy'Q_eq : (((g * k : G) : G ⧸ N)) = (g : G ⧸ N) * (h₁ : G ⧸ N) :=
      hQuniq ((g * k : G) : G ⧸ N)
        ⟨⟨(k : G ⧸ N), Subgroup.mem_map_of_mem _ hkH, QuotientGroup.mk_mul N g k⟩, hy'TQ⟩
    have hgk_coset : g * k ∈ (g * h₁) • (N : Set G) := by
      rw [mem_leftCoset_iff_quotientMk_eq, hy'Q_eq, QuotientGroup.mk_mul]
    exact hNuniq (g * k) ⟨hgk_coset, hy'TN⟩
  refine ⟨T_H \ {1}, hTH_norm.erase_one, ?_⟩
  rwa [Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr h1TH)]

/-- **Quotient correspondence equivalence**: when `N` is a normal subgroup perfect code of `G` and
`N ≤ H`, `H` is a subgroup perfect code of `G` if and only if `H.map (QuotientGroup.mk' N)` is a
subgroup perfect code of `G ⧸ N`. -/
theorem isSubgroupPerfectCode_quotient_iff {N H : Subgroup G} [N.Normal] (hNH : N ≤ H)
    (hN : IsSubgroupPerfectCode N) :
    IsSubgroupPerfectCode H ↔ IsSubgroupPerfectCode (H.map (QuotientGroup.mk' N)) :=
  ⟨fun hH ↦ hH.map_quotientMk' hNH, fun hQ ↦ IsSubgroupPerfectCode.of_quotient hNH hN hQ⟩

end QuotientCorrespondence

end Papers.arxiv_2505_03952
