module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iffat Jahan, Ananya Manas, "Pronormal
   L-subgroups of an L-group", arXiv:2506.21652 (v1), https://arxiv.org/abs/2506.21652, DOI:
   https://doi.org/10.5391/IJFIS.2024.24.1.61. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.LatticeSubgroup.Basic
public import PaperLib.GroupTheory.LatticeSubgroup.ClassicalPronormal
public import PaperLib.GroupTheory.LatticeSubgroup.Normalizer
public import PaperLib.GroupTheory.LatticeSubgroup.Nilpotent
public import PaperLib.GroupTheory.LatticeSubgroup.Pronormal

/-!
# Pronormal $L$-Subgroups and Normality in `arXiv:2506.21652v1`

Formalization of Sections 3 and 4 (excluding the two concrete finite examples) of Iffat Jahan and
Ananya Manas, *"Pronormal $L$-subgroups of an $L$-group"* (`arXiv:2506.21652v1`), proved in Lean
with standard Lean axioms:

1. **Pronormal $L$-subgroups (Section 3)**:
   - Level-subgroup characterization of $L$-point conjugates (`lvl_conj`).
   - Characterization of pronormality for characteristic $L$-subgroups over a nontrivial frame
     (`ofSubgroup_isPronormalIn`, `ofSubgroup_isPronormalIn_iff`, and sharpness
     `ofSubgroup_isPronormalIn_of_subsingleton`).
   - Compatibility of conjugation and level subsets with group homomorphisms (`hom_conj`,
     `hom_conj_mem`, `hom_lev`, `hom_lev_subgroup`), preservation of pronormality under surjective
     homomorphisms when the ambient $L$-group satisfies the sup-property (`hom_prn`), and level
     subgroups of pronormal $L$-subgroups over upper well-ordered frames (`lev_prn`).
2. **Normality, normalizers, maximality, subnormality, and nilpotency (Section 4)**:
   - Conjugate characterization of normality (`nor_conj`, `nor_conj_eq_of_tip_eq`) and proof
     that normal $L$-subgroups are pronormal (`nor_prn`).
   - Coset normalizer properties (`defn_norm1_isNormalIn`, `defn_norm1_largest`,
     `isNormalIn_iff_normalizer_eq`), an explicit counterexample on `Equiv.Perm ℤ` showing that
     the one-sided conjugate supremum `oneSidedNormalizerCand` need not be an $L$-subgroup or
     equal `LSubgroup.normalizer` on infinite non-torsion groups (`def_norm_counterexample`), and
     the two-sided and torsion/finite repairs (`def_norm_symm`, `def_norm_symm_point`,
     `def_norm_of_isOfFinOrder`, `def_norm_of_finite`).
   - Pronormality of the normalizer (`prn_norm`), conjugation of set products (`conj_prod`,
     `conj_prod_of_comm`, `conj_prod_normal`), pronormality of normal-times-pronormal products
     (`prn_setp`), and pronormality of maximal $L$-subgroups (`max_prn`).
   - Normal closure containment (`con_nc`), descent to intermediate $L$-subgroups (`prn_subgp`),
     the subnormality theorem (`subprn`), normalizer-series termination in nilpotent $L$-groups
     (`subnormal`), normal-chain characterization of subnormality (`chain_nc`,
     `chain_nc_of_normal_chain`), subnormality in nilpotent $L$-groups (`nil_subnormal`), and
     coincidence of normality and pronormality in nilpotent $L$-groups (`nil_norprn`).

## Main declarations

- `Papers.arxiv_2506_21652.lvl_conj`,
  `Papers.arxiv_2506_21652.ofSubgroup_isPronormalIn`,
  `Papers.arxiv_2506_21652.ofSubgroup_isPronormalIn_iff`,
  `Papers.arxiv_2506_21652.ofSubgroup_isPronormalIn_of_subsingleton`,
  `Papers.arxiv_2506_21652.hom_conj`, `Papers.arxiv_2506_21652.hom_conj_mem`,
  `Papers.arxiv_2506_21652.hom_lev`, `Papers.arxiv_2506_21652.hom_lev_subgroup`,
  `Papers.arxiv_2506_21652.hom_prn`, `Papers.arxiv_2506_21652.lev_prn`.
- `Papers.arxiv_2506_21652.nor_conj`,
  `Papers.arxiv_2506_21652.nor_conj_eq_of_tip_eq`,
  `Papers.arxiv_2506_21652.nor_prn`,
  `Papers.arxiv_2506_21652.oneSidedNormalizerCand`,
  `Papers.arxiv_2506_21652.def_norm_counterexample`,
  `Papers.arxiv_2506_21652.def_norm_symm`,
  `Papers.arxiv_2506_21652.def_norm_of_isOfFinOrder`,
  `Papers.arxiv_2506_21652.def_norm_of_finite`.
- `Papers.arxiv_2506_21652.prn_norm`, `Papers.arxiv_2506_21652.conj_prod`,
  `Papers.arxiv_2506_21652.prn_setp`, `Papers.arxiv_2506_21652.max_prn`,
  `Papers.arxiv_2506_21652.con_nc`, `Papers.arxiv_2506_21652.prn_subgp`,
  `Papers.arxiv_2506_21652.subprn`, `Papers.arxiv_2506_21652.subnormal`,
  `Papers.arxiv_2506_21652.chain_nc`, `Papers.arxiv_2506_21652.nil_subnormal`,
  `Papers.arxiv_2506_21652.nil_norprn`.

## Source correspondence

Formalizes Sections 3 and 4 of `Pronormal_L-subgroups_of_an_L-group.tex`:
- Theorem 3.2 (lines 232–234): `lvl_conj`.
- Theorem 3.4 (lines 246–248): `ofSubgroup_isPronormalIn`, `ofSubgroup_isPronormalIn_iff`,
  `ofSubgroup_isPronormalIn_of_subsingleton`.
- Lemma 3.5 (lines 334–337): `hom_conj`, `hom_conj_mem`.
- Lemma 3.6 (lines 339–343): `hom_lev`, `hom_lev_subgroup`.
- Theorem 3.7 (lines 345–347): `hom_prn`.
- Theorem 3.8 (lines 381–384): `lev_prn`.
- Lemma 4.1 (lines 424–427): `nor_conj`, `nor_conj_eq_of_tip_eq`.
- Theorem 4.2 (lines 429–431): `nor_prn`.
- Definition 4.4 (lines 481–486): `defn_norm1_isNormalIn`, `defn_norm1_largest`,
  `isNormalIn_iff_normalizer_eq`.
- Theorem 4.5 (lines 490–493): `oneSidedNormalizerCand`, `def_norm_counterexample`,
  `def_norm_symm`, `def_norm_symm_point`, `def_norm_of_isOfFinOrder`, `def_norm_of_finite`.
- Theorem 4.6 (lines 495–497): `prn_norm`.
- Lemma 4.7 (lines 533–537): `conj_prod`, `conj_prod_of_comm`, `conj_prod_normal`.
- Theorem 4.8 (lines 539–541): `prn_setp`.
- Theorem 4.10 (lines 604–606): `max_prn`.
- Lemma 4.13 (lines 644–647): `con_nc`.
- Lemma 4.14 (lines 664–667): `prn_subgp`.
- Theorem 4.15 (lines 669–671): `subprn`.
- Lemma 4.19 (lines 736–739): `subnormal`.
- Lemma 4.20 (lines 741–746): `chain_nc`, `chain_nc_of_normal_chain`.
- Theorem 4.21 (lines 750–752): `nil_subnormal`.
- Corollary 4.22 (lines 756–758): `nil_norprn`.

## Formalization Notes

- Theorem 3.4 (`Pronormal_L-subgroups_of_an_L-group.tex:246–248`) implicitly assumes `0 ≠ 1` in
  `L` (using `1 > 0` in the proof at lines 260–261); this is made explicit via `[Nontrivial L]`
  in `ofSubgroup_isPronormalIn_iff` and shown necessary for the `1_H` pronormal in `1_K` → `H`
  pronormal in `K` direction (Theorem 3.4 `⇐`) in `ofSubgroup_isPronormalIn_of_subsingleton`.
- Theorem 4.5 (`Pronormal_L-subgroups_of_an_L-group.tex:490–493`) claims that
  `⋃ { a_z ∈ μ | η^{a_z} ⊆ η }` equals the coset normalizer `LSubgroup.normalizer η μ` (and
  defines an $L$-subgroup of `μ`) for an arbitrary group `G`. On infinite groups with elements of
  infinite order, this one-sided supremum need not be inversion-invariant (hence need not be an
  $L$-subgroup) and can strictly exceed `LSubgroup.normalizer η μ`; see
  `def_norm_counterexample` on `Equiv.Perm ℤ`. The sharp repairs are the two-sided conjugate
  characterization `def_norm_symm` for arbitrary groups and the one-sided recovery
  `def_norm_of_isOfFinOrder` / `def_norm_of_finite` on torsion or finite groups. Downstream
  results (`prn_norm` and `max_prn`) hold unconditionally over any frame using the coset
  normalizer `LSubgroup.normalizer`.
-/

public section

namespace Papers.arxiv_2506_21652

/-! ### Section 3: Pronormal $L$-Subgroups -/

section Section3

/-- Level-subgroup characterization of conjugate $L$-subgroups: assuming
`LSubset.tip (ν : G → L) = a ⊓ LSubset.tip (η : G → L)`, we have `ν = η.conjPt a z` iff every
level subgroup of `ν` at `t ≤ LSubset.tip (ν : G → L)` equals `Subgroup.conj z⁻¹` applied to the
corresponding level subgroup of `η`. (Generalizes the source statement by omitting unused ambient
containment assumptions.) -/
theorem lvl_conj {G L : Type*} [Group G] [CompleteLattice L]
    {η ν : LSubgroup G L} {a : L} {z : G}
    (htip : LSubset.tip (ν : G → L) = a ⊓ LSubset.tip (η : G → L)) :
    ν = η.conjPt a z ↔
      ∀ (t : L) (ht : t ≤ LSubset.tip (ν : G → L)),
        ν.levelSubgroup t (ν.tip_eq_apply_one ▸ ht) =
          Subgroup.conj z⁻¹
            (η.levelSubgroup t
              (η.tip_eq_apply_one ▸ (ht.trans (htip.le.trans inf_le_right)))) := by
  have h1 : ν 1 = a ⊓ η 1 := by
    simpa only [LSubgroup.tip_eq_apply_one] using htip
  rw [LSubgroup.conjPt_eq_iff_levelSubgroup_conj h1]
  refine ⟨fun h t ht ↦ h t (ν.tip_eq_apply_one ▸ ht), fun h t ht ↦ ?_⟩
  exact h t (ν.tip_eq_apply_one.symm ▸ ht)

/-- If `H` is pronormal in `K` as classical subgroups of `G`, then `LSubgroup.ofSubgroup H` is
pronormal in `LSubgroup.ofSubgroup K` over any complete lattice `L`. -/
theorem ofSubgroup_isPronormalIn {G L : Type*} [Group G] [CompleteLattice L]
    {H K : Subgroup G} (hHK : H.IsPronormalIn K) :
    (LSubgroup.ofSubgroup (L := L) H).IsPronormalIn (LSubgroup.ofSubgroup K) :=
  LSubgroup.ofSubgroup_isPronormalIn hHK

/-- Over a nontrivial frame, `LSubgroup.ofSubgroup H` is pronormal in `LSubgroup.ofSubgroup K`
iff `H` is pronormal in `K`. The `[Nontrivial L]` assumption makes explicit the standing
convention `⊥ ≠ ⊤` (`0 ≠ 1` in `L`). -/
theorem ofSubgroup_isPronormalIn_iff {G L : Type*} [Group G] [Order.Frame L] [Nontrivial L]
    {H K : Subgroup G} (hHK : H ≤ K) :
    (LSubgroup.ofSubgroup (L := L) H).IsPronormalIn (LSubgroup.ofSubgroup K) ↔
      H.IsPronormalIn K :=
  LSubgroup.ofSubgroup_isPronormalIn_iff hHK

/-- Sharpness of `[Nontrivial L]` in `ofSubgroup_isPronormalIn_iff`: over any trivial complete
lattice (`Subsingleton L`, where `0 = 1`), `LSubgroup.ofSubgroup S` equals `⊤` for every subgroup
`S`, so `LSubgroup.ofSubgroup H` is unconditionally pronormal in `LSubgroup.ofSubgroup K` even
when `H` is not pronormal in `K`. -/
theorem ofSubgroup_isPronormalIn_of_subsingleton {G L : Type*} [Group G] [CompleteLattice L]
    [Subsingleton L] (H K : Subgroup G) :
    (LSubgroup.ofSubgroup (L := L) H).IsPronormalIn (LSubgroup.ofSubgroup K) := by
  have heq : ∀ S : Subgroup G, LSubgroup.ofSubgroup (L := L) S = ⊤ := fun S ↦
    LSubgroup.ext (funext fun _ ↦ Subsingleton.elim _ _)
  rw [heq H, heq K]
  exact LSubgroup.isPronormalIn_self ⊤

/-- Homomorphic images over a frame commute with $L$-point conjugation:
`(η.conjPt a z).map f = (η.map f).conjPt a (f z)`. (Generalizes the source statement by
omitting unused ambient `μ` assumptions.) -/
theorem hom_conj {G H L : Type*} [Group G] [Group H] [Order.Frame L]
    (f : G →* H) (η : LSubgroup G L) (a : L) (z : G) :
    (η.conjPt a z).map f = (η.map f).conjPt a (f z) :=
  LSubgroup.map_conjPt f η a z

/-- Ambient containment variant of `hom_conj`: when `η ≤ μ` and `a ≤ μ z`, `η.map f ≤ μ.map f`,
`a ≤ (μ.map f) (f z)`, and `(η.conjPt a z).map f = (η.map f).conjPt a (f z)`. -/
theorem hom_conj_mem {G H L : Type*} [Group G] [Group H] [Order.Frame L]
    (f : G →* H) {η μ : LSubgroup G L} (hημ : η ≤ μ) {a : L} {z : G} (haz : a ≤ μ z) :
    η.map f ≤ μ.map f ∧ a ≤ (μ.map f) (f z) ∧
      (η.conjPt a z).map f = (η.map f).conjPt a (f z) :=
  ⟨LSubgroup.map_mono hημ, haz.trans (LSubset.le_map_apply f (μ : G → L) z),
    LSubgroup.map_conjPt f η a z⟩

/-- Homomorphic images of level subsets satisfy
`f '' LSubset.level (η : G → L) t ⊆ LSubset.level (LSubset.map f (η : G → L)) t` for all `t : L`.
(Generalizes the source statement to arbitrary `t : L` without unused ambient hypotheses.) -/
theorem hom_lev {G H L : Type*} [Group G] [Group H] [CompleteLattice L]
    (f : G →* H) (η : LSubgroup G L) (t : L) :
    f '' LSubset.level (η : G → L) t ⊆ LSubset.level (LSubset.map f (η : G → L)) t :=
  LSubset.map_level_subset f (η : G → L) t

/-- Bundled level-subgroup version of `hom_lev` over a frame: for `t ≤ η 1`, the homomorphic
image of `η.levelSubgroup t ht` lies in the corresponding level subgroup of `η.map f`. -/
theorem hom_lev_subgroup {G H L : Type*} [Group G] [Group H] [Order.Frame L]
    (f : G →* H) (η : LSubgroup G L) {t : L} (ht : t ≤ η 1) :
    (η.levelSubgroup t ht).map f ≤
      (η.map f).levelSubgroup t (ht.trans (LSubgroup.map_one_eq_apply_one f η).ge) := by
  rintro _ ⟨x, hx, rfl⟩
  exact (LSubgroup.mem_levelSubgroup_iff.mp hx).trans (LSubset.le_map_apply f (η : G → L) x)

/-- Over a frame, the image of a pronormal $L$-subgroup of `μ` under a surjective group
homomorphism `f : G →* H` is pronormal in `μ.map f`, provided `μ` has the sup-property. -/
theorem hom_prn {G H L : Type*} [Group G] [Group H] [Order.Frame L]
    {f : G →* H} (hf : Function.Surjective f) {η μ : LSubgroup G L}
    (hsup : LSubset.HasSupProperty (μ : G → L)) (hη : η.IsPronormalIn μ) :
    (η.map f).IsPronormalIn (μ.map f) :=
  hη.map hf hsup

/-- If `L` is an upper well-ordered frame and `η` is pronormal in `μ`, then every level subgroup
`η.levelSubgroup t ht` (`t ≤ η 1`) is pronormal in `μ.levelSubgroup t _`. -/
theorem lev_prn {G L : Type*} [Group G] [Order.Frame L]
    (hL : ∀ S : Set L, S.Nonempty → sSup S ∈ S)
    {η μ : LSubgroup G L} (hη : η.IsPronormalIn μ) (t : L) (ht : t ≤ η 1) :
    (η.levelSubgroup t ht).IsPronormalIn (μ.levelSubgroup t (ht.trans (hη.le 1))) :=
  hη.levelSubgroup hL t ht

end Section3

/-! ### Section 4: Pronormal $L$-Subgroups and Normality -/

section Section4

/-- Conjugate characterization of normality: `η.IsNormalIn μ` iff `η ≤ μ` and `η.conjPt a z ≤ η`
for every $L$-point `a ≤ μ z`. -/
theorem nor_conj {G L : Type*} [Group G] [CompleteLattice L] {η μ : LSubgroup G L} :
    η.IsNormalIn μ ↔ η ≤ μ ∧ ∀ (a : L) (z : G), a ≤ μ z → η.conjPt a z ≤ η :=
  LSubgroup.isNormalIn_iff_forall_conjPt_le

/-- If `η.IsNormalIn μ`, `a ≤ μ z`, and `LSubset.tip (η.conjPt a z : G → L) = LSubset.tip η`,
then `η.conjPt a z = η`. -/
theorem nor_conj_eq_of_tip_eq {G L : Type*} [Group G] [CompleteLattice L]
    {η μ : LSubgroup G L} (hημ : η.IsNormalIn μ) {a : L} {z : G} (haz : a ≤ μ z)
    (htip : LSubset.tip (η.conjPt a z : G → L) = LSubset.tip (η : G → L)) :
    η.conjPt a z = η :=
  hημ.conjPt_eq_of_tip_eq' haz htip

/-- Every normal $L$-subgroup of `μ` is pronormal in `μ`. -/
theorem nor_prn {G L : Type*} [Group G] [CompleteLattice L]
    {η μ : LSubgroup G L} (hημ : η.IsNormalIn μ) : η.IsPronormalIn μ :=
  hημ.isPronormalIn

/-- When `η ≤ μ`, `η` is normal in `LSubgroup.normalizer η μ`. -/
theorem defn_norm1_isNormalIn {G L : Type*} [Group G] [Order.Frame L]
    {η μ : LSubgroup G L} (hημ : η ≤ μ) : η.IsNormalIn (LSubgroup.normalizer η μ) :=
  LSubgroup.isNormalIn_normalizer hημ

/-- `LSubgroup.normalizer η μ` contains every $L$-subgroup `θ ≤ μ` in which `η` is normal. -/
theorem defn_norm1_largest {G L : Type*} [Group G] [Order.Frame L]
    {η θ μ : LSubgroup G L} (hθμ : θ ≤ μ) (hηθ : η.IsNormalIn θ) :
    θ ≤ LSubgroup.normalizer η μ :=
  LSubgroup.le_normalizer_of_isNormalIn hθμ hηθ

/-- For `η ≤ μ`, `η` is normal in `μ` iff `LSubgroup.normalizer η μ = μ`. -/
theorem isNormalIn_iff_normalizer_eq {G L : Type*} [Group G] [Order.Frame L]
    {η μ : LSubgroup G L} (hημ : η ≤ μ) :
    η.IsNormalIn μ ↔ LSubgroup.normalizer η μ = μ :=
  LSubgroup.isNormalIn_iff_normalizer_eq hημ

/-- The one-sided conjugate supremum `x ↦ ⨆ a ∈ {a : L | a ≤ μ x ∧ η.conjPt a x ≤ η}, a`,
corresponding to `⋃ { a_z ∈ μ | η^{a_z} ⊆ η }`. On torsion and finite groups it equals
`LSubgroup.normalizer η μ`, whereas on infinite non-torsion groups it can fail to be an
$L$-subgroup. -/
@[expose] def oneSidedNormalizerCand {G L : Type*} [Group G] [CompleteLattice L]
    (η μ : LSubgroup G L) (x : G) : L :=
  ⨆ a ∈ {a : L | a ≤ μ x ∧ η.conjPt a x ≤ η}, a

/-- Definitional formula for `oneSidedNormalizerCand`. -/
lemma oneSidedNormalizerCand_def {G L : Type*} [Group G] [CompleteLattice L]
    (η μ : LSubgroup G L) (x : G) :
    oneSidedNormalizerCand η μ x = ⨆ a ∈ {a : L | a ≤ μ x ∧ η.conjPt a x ≤ η}, a :=
  rfl

/-- Pointwise evaluation formula for `oneSidedNormalizerCand`. -/
@[simp, grind =]
lemma oneSidedNormalizerCand_apply {G L : Type*} [Group G] [CompleteLattice L]
    (η μ : LSubgroup G L) (x : G) :
    oneSidedNormalizerCand η μ x = ⨆ a ∈ {a : L | a ≤ μ x ∧ η.conjPt a x ≤ η}, a :=
  rfl

/-- $L$-point union characterization of `oneSidedNormalizerCand`. -/
theorem oneSidedNormalizerCand_eq_iSup_point {G L : Type*} [Group G] [CompleteLattice L]
    (η μ : LSubgroup G L) (x : G) :
    oneSidedNormalizerCand η μ x =
      ⨆ z : G, ⨆ a ∈ {a : L | a ≤ μ z ∧ η.conjPt a z ≤ η}, LSubset.point a z x := by
  refine le_antisymm ?_ ?_
  · rw [oneSidedNormalizerCand_apply]
    refine iSup₂_le fun a ha ↦ ?_
    have hpt : a ≤ LSubset.point a x x := (LSubset.point_apply_self a x).ge
    exact hpt.trans (le_iSup_of_le x (le_iSup_of_le a (le_iSup_of_le ha le_rfl)))
  · refine iSup_le fun z ↦ iSup₂_le fun a ha ↦ ?_
    by_cases hzx : z = x
    · subst hzx
      simp only [LSubset.point_apply_self, oneSidedNormalizerCand_apply]
      exact le_iSup_of_le a (le_iSup_of_le ha le_rfl)
    · rw [LSubset.point_apply_of_ne a (Ne.symm hzx)]
      exact bot_le

/-- Pointwise stabilizer in `Equiv.Perm ℤ` of the non-positive integers `{n : ℤ | n ≤ 0}`. -/
@[expose] def permIntFixNonpos : Subgroup (Equiv.Perm ℤ) where
  carrier := {σ : Equiv.Perm ℤ | ∀ n : ℤ, n ≤ 0 → σ n = n}
  mul_mem' hσ hτ n hn := by
    rw [Equiv.Perm.mul_apply, hτ n hn, hσ n hn]
  one_mem' _ _ := rfl
  inv_mem' {σ} hσ n hn := by
    calc
      (σ⁻¹ : Equiv.Perm ℤ) n = σ⁻¹ (σ n) := by rw [hσ n hn]
      _ = n := σ.symm_apply_apply n

/-- Definitional formula for `permIntFixNonpos`. -/
lemma permIntFixNonpos_def :
    (permIntFixNonpos : Set (Equiv.Perm ℤ)) =
      {σ : Equiv.Perm ℤ | ∀ n : ℤ, n ≤ 0 → σ n = n} :=
  rfl

/-- Membership characterization for `permIntFixNonpos`. -/
@[simp, grind =]
lemma mem_permIntFixNonpos_iff {σ : Equiv.Perm ℤ} :
    σ ∈ permIntFixNonpos ↔ ∀ n : ℤ, n ≤ 0 → σ n = n :=
  Iff.rfl

private def intShift : Equiv.Perm ℤ where
  toFun n := n + 1
  invFun n := n - 1
  left_inv n := add_sub_cancel_right n 1
  right_inv n := sub_add_cancel n 1

/-- Counterexample on `Equiv.Perm ℤ` over any nontrivial frame `L` showing that
`oneSidedNormalizerCand` fails to be inversion-invariant (hence fails to be an $L$-subgroup) and
strictly differs from `LSubgroup.normalizer`. Here `η = LSubgroup.ofSubgroup permIntFixNonpos` is
a proper $L$-subgroup of `μ = ⊤`. -/
theorem def_norm_counterexample (L : Type*) [Order.Frame L] [Nontrivial L] :
    let η : LSubgroup (Equiv.Perm ℤ) L := LSubgroup.ofSubgroup permIntFixNonpos
    let μ : LSubgroup (Equiv.Perm ℤ) L := ⊤
    η.IsProperIn μ ∧
      ¬ IsLSubgroup (oneSidedNormalizerCand η μ) ∧
      oneSidedNormalizerCand η μ ≠ (LSubgroup.normalizer η μ : Equiv.Perm ℤ → L) := by
  intro η μ
  let s : Equiv.Perm ℤ := Equiv.swap (0 : ℤ) 1
  have hs_not : s ∉ permIntFixNonpos := by
    intro hs
    have h0 := hs 0 le_rfl
    have h1 : s 0 = 1 := Equiv.swap_apply_left (0 : ℤ) 1
    exact absurd (h1.symm.trans h0) (by decide)
  have hproper : η.IsProperIn μ := by
    refine ⟨le_top, ⟨1, s, ?_⟩, ?_⟩
    · rw [LSubgroup.ofSubgroup_apply_of_mem permIntFixNonpos.one_mem,
        LSubgroup.ofSubgroup_apply_of_notMem hs_not]
      exact top_ne_bot
    · intro heq
      have hval := congrArg (fun ν : LSubgroup (Equiv.Perm ℤ) L ↦ ν s) heq
      rw [LSubgroup.ofSubgroup_apply_of_notMem hs_not, LSubgroup.top_apply] at hval
      exact bot_ne_top hval
  have hconj_inv : η.conjPt (⊤ : L) intShift⁻¹ ≤ η := by
    intro g
    rw [LSubgroup.conjPt_apply, top_inf_eq, inv_inv]
    classical
    by_cases hg : intShift⁻¹ * g * intShift ∈ permIntFixNonpos
    · have hgH : g ∈ permIntFixNonpos := by
        intro m hm
        have hstep : (intShift⁻¹ * g * intShift) (m - 1) = m - 1 := hg (m - 1) (by omega)
        have hval : (intShift⁻¹ * g * intShift) (m - 1) = g m - 1 := by
          simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
          have h1 : intShift (m - 1) = m := sub_add_cancel m 1
          rw [h1]
          rfl
        rw [hval] at hstep
        omega
      rw [LSubgroup.ofSubgroup_apply_of_mem hgH]
      exact le_top
    · rw [LSubgroup.ofSubgroup_apply_of_notMem hg]
      exact bot_le
  have hcand_inv : oneSidedNormalizerCand η μ intShift⁻¹ = ⊤ := by
    refine le_antisymm le_top ?_
    rw [oneSidedNormalizerCand_apply]
    exact le_iSup_of_le (⊤ : L) (le_iSup_of_le ⟨le_top, hconj_inv⟩ le_rfl)
  have hshift_s_mem : intShift * s * intShift⁻¹ ∈ permIntFixNonpos := by
    intro n hn
    have hne0 : n - 1 ≠ 0 := by omega
    have hne1 : n - 1 ≠ 1 := by omega
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    have hsymm : intShift.symm n = n - 1 := rfl
    have hswap : s (n - 1) = n - 1 := Equiv.swap_apply_of_ne_of_ne hne0 hne1
    rw [hsymm, hswap]
    exact sub_add_cancel n 1
  have hconj_le_bot : ∀ a : L, η.conjPt a intShift ≤ η → a ≤ ⊥ := by
    intro a ha
    have hs_le := ha s
    rw [LSubgroup.conjPt_apply, LSubgroup.ofSubgroup_apply_of_mem hshift_s_mem, inf_top_eq,
      LSubgroup.ofSubgroup_apply_of_notMem hs_not] at hs_le
    exact hs_le
  have hcand_shift : oneSidedNormalizerCand η μ intShift = ⊥ := by
    refine le_antisymm ?_ bot_le
    rw [oneSidedNormalizerCand_apply]
    exact iSup₂_le fun a ha ↦ hconj_le_bot a ha.2
  have hnot_lsub : ¬ IsLSubgroup (oneSidedNormalizerCand η μ) := by
    intro hsub
    have hinv := hsub.2 intShift⁻¹
    rw [inv_inv, hcand_shift, hcand_inv] at hinv
    exact bot_ne_top hinv
  have hnorm_inv : (LSubgroup.normalizer η μ) intShift⁻¹ = ⊥ := by
    refine le_antisymm ?_ bot_le
    rw [LSubgroup.normalizer_eq_iSup_conjPt_symm]
    refine iSup₂_le fun a ha ↦ ?_
    rw [inv_inv] at ha
    exact hconj_le_bot a ha.2.2
  have hne_norm : oneSidedNormalizerCand η μ ≠
      (LSubgroup.normalizer η μ : Equiv.Perm ℤ → L) := by
    intro heq
    have hval := congrFun heq intShift⁻¹
    rw [hcand_inv, hnorm_inv] at hval
    exact top_ne_bot hval
  exact ⟨hproper, hnot_lsub, hne_norm⟩

/-- General symmetric conjugate characterization of `LSubgroup.normalizer` over any frame:
`(LSubgroup.normalizer η μ) x = ⨆ a ∈ {a : L | a ≤ μ x ∧ η.conjPt a x ≤ η ∧ η.conjPt a x⁻¹ ≤ η}, a`.
-/
theorem def_norm_symm {G L : Type*} [Group G] [Order.Frame L]
    (η μ : LSubgroup G L) (x : G) :
    (LSubgroup.normalizer η μ) x =
      ⨆ a ∈ {a : L | a ≤ μ x ∧ η.conjPt a x ≤ η ∧ η.conjPt a x⁻¹ ≤ η}, a :=
  LSubgroup.normalizer_eq_iSup_conjPt_symm η μ x

/-- $L$-point union form of the symmetric conjugate characterization `def_norm_symm`. -/
theorem def_norm_symm_point {G L : Type*} [Group G] [Order.Frame L]
    (η μ : LSubgroup G L) (x : G) :
    (LSubgroup.normalizer η μ) x =
      ⨆ z : G, ⨆ a ∈ {a : L | a ≤ μ z ∧ η.conjPt a z ≤ η ∧ η.conjPt a z⁻¹ ≤ η},
        LSubset.point a z x :=
  LSubgroup.normalizer_eq_iSup_point_conjPt_symm η μ x

/-- Recovery of the one-sided conjugate formula for `LSubgroup.normalizer` on torsion groups. -/
theorem def_norm_of_isOfFinOrder {G L : Type*} [Group G] [Order.Frame L]
    (η μ : LSubgroup G L) (htor : ∀ z : G, IsOfFinOrder z) (x : G) :
    (LSubgroup.normalizer η μ) x = oneSidedNormalizerCand η μ x :=
  LSubgroup.normalizer_eq_iSup_conjPt_of_isOfFinOrder η μ htor x

/-- Recovery of the one-sided conjugate formula for `LSubgroup.normalizer` on finite groups. -/
theorem def_norm_of_finite {G L : Type*} [Group G] [Order.Frame L] [Finite G]
    (η μ : LSubgroup G L) (x : G) :
    (LSubgroup.normalizer η μ) x = oneSidedNormalizerCand η μ x :=
  LSubgroup.normalizer_eq_iSup_conjPt_of_finite η μ x

/-- Over a frame, if `η` is pronormal in `μ` and has the same tip as `μ`, then
`LSubgroup.normalizer η μ` is pronormal in `μ`. -/
theorem prn_norm {G L : Type*} [Group G] [Order.Frame L] {η μ : LSubgroup G L}
    (hη : η.IsPronormalIn μ) (htip : LSubset.tip (η : G → L) = LSubset.tip (μ : G → L)) :
    (LSubgroup.normalizer η μ).IsPronormalIn μ :=
  hη.normalizer htip

/-- Over a frame, $L$-point conjugation distributes over `LSubset.setProd` on $L$-subgroups.
(Generalizes the source statement by omitting unused ambient `μ` assumptions.) -/
theorem conj_prod {G L : Type*} [Group G] [Order.Frame L]
    (η ν : LSubgroup G L) (a : L) (z : G) :
    (fun x ↦ a ⊓ LSubset.setProd (η : G → L) ν (z * x * z⁻¹)) =
      LSubset.setProd (η.conjPt a z : G → L) (ν.conjPt a z) :=
  LSubgroup.conjPt_setProd_eq η ν a z

/-- Bundled commuting set-product variant of `conj_prod`. -/
theorem conj_prod_of_comm {G L : Type*} [Group G] [Order.Frame L] {η ν : LSubgroup G L}
    (hcomm : LSubset.setProd (η : G → L) ν = LSubset.setProd (ν : G → L) η) (a : L) (z : G) :
    (LSubgroup.setProdOfComm hcomm).conjPt a z =
      LSubgroup.setProdOfComm (LSubgroup.setProd_conjPt_comm hcomm a z) :=
  LSubgroup.conjPt_setProdOfComm hcomm a z

/-- Bundled normal set-product variant of `conj_prod`. -/
theorem conj_prod_normal {G L : Type*} [Group G] [Order.Frame L] {η ν μ : LSubgroup G L}
    (hη : η.IsNormalIn μ) (hν : ν ≤ μ) (a : L) (z : G) :
    (LSubgroup.setProdNormal hη hν).conjPt a z =
      LSubgroup.setProdOfComm
        (LSubgroup.setProd_conjPt_comm (LSubgroup.setProd_comm_of_isNormalIn hη hν) a z) :=
  LSubgroup.conjPt_setProdNormal hη hν a z

/-- Over a frame, if `η` is normal in `μ`, `ν` is pronormal in `μ`, and `η` and `ν` share the
same tip, then their set product `LSubgroup.setProdNormal hη hν.le` is pronormal in `μ`. -/
theorem prn_setp {G L : Type*} [Group G] [Order.Frame L] {η ν μ : LSubgroup G L}
    (hη : η.IsNormalIn μ) (hν : ν.IsPronormalIn μ)
    (htip : LSubset.tip (η : G → L) = LSubset.tip (ν : G → L)) :
    (LSubgroup.setProdNormal hη hν.le).IsPronormalIn μ :=
  hη.setProdNormal_isPronormalIn hν htip

/-- Every maximal $L$-subgroup of `μ` over a frame is pronormal in `μ`. -/
theorem max_prn {G L : Type*} [Group G] [Order.Frame L] {η μ : LSubgroup G L}
    (hmax : η.IsMaximalIn μ) : η.IsPronormalIn μ :=
  hmax.isPronormalIn

/-- Every conjugate `η.conjPt a z` by an $L$-point `a ≤ μ z` is contained in the normal closure
`LSubgroup.normalClosure η μ`. (Generalizes the source statement by omitting unused `η ≤ μ`.) -/
theorem con_nc {G L : Type*} [Group G] [CompleteLattice L]
    (η μ : LSubgroup G L) {a : L} {z : G} (haz : a ≤ μ z) :
    η.conjPt a z ≤ LSubgroup.normalClosure η μ :=
  LSubgroup.conjPt_le_normalClosure haz

/-- Pronormality descends to any intermediate $L$-subgroup `η ≤ ν ≤ μ`. -/
theorem prn_subgp {G L : Type*} [Group G] [CompleteLattice L] {η ν μ : LSubgroup G L}
    (hη : η.IsPronormalIn μ) (hην : η ≤ ν) (hνμ : ν ≤ μ) : η.IsPronormalIn ν :=
  hη.mono hην hνμ

/-- Over a frame, an $L$-subgroup that is both pronormal and subnormal in `μ` is normal in `μ`. -/
theorem subprn {G L : Type*} [Group G] [Order.Frame L] {η μ : LSubgroup G L}
    (hp : η.IsPronormalIn μ) (hs : η.IsSubnormalIn μ) : η.IsNormalIn μ :=
  hp.isNormalIn_of_isSubnormalIn hs

/-- In a nilpotent $L$-group `μ` over a frame, the ascending normalizer series of any
$L$-subgroup `η ≤ μ` sharing the tip and tail of `μ` terminates at `μ` in at most `c` steps,
where `c` witnesses nilpotency of `μ`. -/
theorem subnormal {G L : Type*} [Group G] [Order.Frame L] {η μ : LSubgroup G L}
    (hμ : μ.IsNilpotent) (hημ : η ≤ μ)
    (htip : LSubset.tip (η : G → L) = LSubset.tip (μ : G → L))
    (htail : LSubset.tail (η : G → L) = LSubset.tail (μ : G → L)) :
    ∃ c : ℕ, LSubgroup.descendingCentralChain μ c = μ.trivialSubgroup ∧
      LSubgroup.normalizerSeries η μ c = μ :=
  LSubgroup.normalizerSeries_eq_top_of_isNilpotent hμ hημ htip htail

/-- Ascending normal-chain characterization of subnormality: over a frame, `η` is subnormal in
`μ` iff there exists a finite monotone ascending normal chain from `η` to `μ`. (Generalizes the
source statement by omitting the separate `η ≤ μ` hypothesis, which follows from both sides.) -/
theorem chain_nc {G L : Type*} [Group G] [Order.Frame L] {η μ : LSubgroup G L} :
    η.IsSubnormalIn μ ↔
      ∃ (n : ℕ) (θ : ℕ → LSubgroup G L),
        Monotone θ ∧ θ 0 = η ∧ θ n = μ ∧ ∀ i < n, (θ i).IsNormalIn (θ (i + 1)) :=
  LSubgroup.isSubnormalIn_iff_exists_ascending_chain

/-- Variant of `chain_nc` without the `Monotone θ` requirement on the finite normal chain. -/
theorem chain_nc_of_normal_chain {G L : Type*} [Group G] [Order.Frame L] {η μ : LSubgroup G L} :
    η.IsSubnormalIn μ ↔
      ∃ (n : ℕ) (θ : ℕ → LSubgroup G L),
        θ 0 = η ∧ θ n = μ ∧ ∀ i < n, (θ i).IsNormalIn (θ (i + 1)) :=
  LSubgroup.isSubnormalIn_iff_exists_normal_chain

/-- In a nilpotent $L$-group `μ` over a frame, every $L$-subgroup `η ≤ μ` having the same tip
and tail as `μ` is subnormal in `μ`. -/
theorem nil_subnormal {G L : Type*} [Group G] [Order.Frame L] {η μ : LSubgroup G L}
    (hμ : μ.IsNilpotent) (hημ : η ≤ μ)
    (htip : LSubset.tip (η : G → L) = LSubset.tip (μ : G → L))
    (htail : LSubset.tail (η : G → L) = LSubset.tail (μ : G → L)) :
    η.IsSubnormalIn μ :=
  LSubgroup.IsSubnormalIn.of_isNilpotent hμ hημ htip htail

/-- In a nilpotent $L$-group `μ` over a frame, an $L$-subgroup `η ≤ μ` having the same tip and
tail as `μ` is normal in `μ` iff it is pronormal in `μ`. -/
theorem nil_norprn {G L : Type*} [Group G] [Order.Frame L] {η μ : LSubgroup G L}
    (hμ : μ.IsNilpotent) (hημ : η ≤ μ)
    (htip : LSubset.tip (η : G → L) = LSubset.tip (μ : G → L))
    (htail : LSubset.tail (η : G → L) = LSubset.tail (μ : G → L)) :
    η.IsNormalIn μ ↔ η.IsPronormalIn μ :=
  LSubgroup.IsPronormalIn.isNormalIn_iff_of_isNilpotent hμ hημ htip htail

end Section4

end Papers.arxiv_2506_21652
