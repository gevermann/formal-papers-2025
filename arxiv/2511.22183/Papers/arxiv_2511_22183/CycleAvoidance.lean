module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Xuantai Wu, Jingjie Lv,
   Qinshan Zhang, Shu-Tao Xia, "Constructions of block MDS LDPC codes from punctured circulant
   matrices", arXiv:2511.22183 (v1), https://arxiv.org/abs/2511.22183. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_22183/README.md.
-/

public import Papers.arxiv_2511_22183.TannerGirth

/-!
# Cycle Avoidance and Shift Algebra for Higher-Weight Circulant Blocks

This module formalizes the combinatorial cycle-avoidance criteria and circulant shift/Frobenius
power identities in Section 4 (lines 527–775) of Hongwei Zhu, Xuantai Wu, Jingjie Lv, Qinshan
Zhang, and Shu-Tao Xia, *"Constructions of block MDS LDPC codes from punctured circulant matrices"*
(`arXiv:2511.22183v1`), under standard Lean axioms:

1. **Exponent index sets, circulant indicator matrices, diagonal shift lines, and modular
   difference sets**:
   first-row indicator vectors (`indexVec`), circulant indicator matrices (`cmOfIndexSet`),
   diagonal shift lines (`shiftLine`) and their exact support correspondence with `cmOfIndexSet`
   (`cmOfIndexSet_entry_ne_zero_iff`, `cmOfIndexSet_entry_ne_zero_iff_mem_shiftLine`), nonzero
   modular difference sets (`modDiffSet`) and their cardinality characterization of modular Golomb
   rulers (`card_modDiffSet_eq_iff_isModularGolombRuler`), pointwise `Finset (ZMod N)` sumsets and
   difference sets (`Pointwise` `+` and `-`), and the motivating $N = 7$ weight-$2$ power density
   example (`isFourCycleFree_cmOfIndexSet_zero_one_fin7`,
   `not_isFourCycleFree_cmOfIndexSet_zero_one_cube_fin7`).
2. **Absence of $4$-cycles and exact Tanner-graph girth in single, $1 \times 2$, $2 \times 1$, and
   $2 \times 2$ circulant blocks**:
   $4$-cycle freeness and extended girth $\ge 6$ for modular Golomb rulers
   (`isFourCycleFree_cmOfIndexSet_of_isModularGolombRuler`,
   `six_le_egirth_cmOfIndexSet_of_isModularGolombRuler`), exact extended and $\mathbb{N}$-valued
   Tanner-graph girth formulas $2 \cdot \mathrm{addOrderOf}(u_2 - u_1) = 2 N / \gcd(N, i_2 - i_1) >
   4$ for odd-$N$ weight-$2$ circulant matrices
   (`egirth_tannerGraph_cmOfIndexSet_pair_addOrderOf`,
   `girth_tannerGraph_cmOfIndexSet_pair_addOrderOf`,
   `egirth_tannerGraph_cmOfIndexSet_pair_eq`, `girth_tannerGraph_cmOfIndexSet_pair_eq`), horizontal
   $1 \times 2$ and vertical $2 \times 1$ disjoint-difference criteria
   (`isFourCycleFree_horizontal_two_cmOfIndexSet`, `six_le_egirth_horizontal_two_cmOfIndexSet`,
   `isFourCycleFree_vertical_two_cmOfIndexSet`, `six_le_egirth_vertical_two_cmOfIndexSet`), the
   three-part Golomb/difference/sumset condition (`TwoByTwoGolombSumDisjoint`) ensuring absence of
   $4$-cycles and extended girth $\ge 6$ in $2 \times 2$ and $r \times m$ circulant block matrices
   (`isFourCycleFree_twoByTwo_cmOfIndexSet`, `six_le_egirth_twoByTwo_cmOfIndexSet`,
   `isFourCycleFree_blockParityCheckMatrix_of_twoByTwo`), and verification of
   `TwoByTwoGolombSumDisjoint` for $2$-element index sets and their $2$-scalings modulo prime
   $N > 3$ (`twoByTwoGolombSumDisjoint_image_two_pow_of_card_two`).
3. **Circulant shift polynomial evaluation and Frobenius $2^k$-powers of indicator circulants**:
   evaluation of `Matrix.circulantPoly` and general polynomials at `circulantShiftMatrix`
   (`aeval_circulantShiftMatrix_circulantPoly`, `circulantShiftMatrix_pow_self`,
   `aeval_circulantShiftMatrix_apply_eq_row_zero`, `aeval_circulantShiftMatrix_eq_zero_iff_dvd`)
   and the characteristic-$2$ identity $\mathrm{CM}(I)^{2^k} = \mathrm{CM}(2^k \cdot I)$ for odd
   $N$ (`cmOfIndexSet_pow_two_pow`).

## Main declarations

* `Papers.arxiv-2511.22183.indexVec`, `Papers.arxiv-2511.22183.cmOfIndexSet`,
  `Papers.arxiv-2511.22183.shiftLine`, `Papers.arxiv-2511.22183.modDiffSet`
* `Papers.arxiv-2511.22183.isCirculantWeight_indexVec`,
  `Papers.arxiv-2511.22183.indexVec_injective`,
  `Papers.arxiv-2511.22183.sum_indexVec_eq_zero_of_even`,
  `Papers.arxiv-2511.22183.cmOfIndexSet_entry_ne_zero_iff`,
  `Papers.arxiv-2511.22183.cmOfIndexSet_entry_ne_zero_iff_mem_shiftLine`,
  `Papers.arxiv-2511.22183.card_modDiffSet_eq_iff_isModularGolombRuler`,
  `Papers.arxiv-2511.22183.isFourCycleFree_cmOfIndexSet_zero_one_fin7`,
  `Papers.arxiv-2511.22183.not_isFourCycleFree_cmOfIndexSet_zero_one_cube_fin7`
* `Papers.arxiv-2511.22183.isFourCycleFree_cmOfIndexSet_of_isModularGolombRuler`,
  `Papers.arxiv-2511.22183.six_le_egirth_cmOfIndexSet_of_isModularGolombRuler`,
  `Papers.arxiv-2511.22183.isModularGolombRuler_pair_of_odd`,
  `Papers.arxiv-2511.22183.isFourCycleFree_cmOfIndexSet_pair_of_odd`,
  `Papers.arxiv-2511.22183.six_le_egirth_cmOfIndexSet_pair_of_odd`,
  `Papers.arxiv-2511.22183.egirth_tannerGraph_cmOfIndexSet_pair_addOrderOf`,
  `Papers.arxiv-2511.22183.girth_tannerGraph_cmOfIndexSet_pair_addOrderOf`,
  `Papers.arxiv-2511.22183.egirth_tannerGraph_cmOfIndexSet_pair_eq`,
  `Papers.arxiv-2511.22183.girth_tannerGraph_cmOfIndexSet_pair_eq`
* `Papers.arxiv-2511.22183.isFourCycleFree_horizontal_two_cmOfIndexSet`,
  `Papers.arxiv-2511.22183.six_le_egirth_horizontal_two_cmOfIndexSet`,
  `Papers.arxiv-2511.22183.isFourCycleFree_vertical_two_cmOfIndexSet`,
  `Papers.arxiv-2511.22183.six_le_egirth_vertical_two_cmOfIndexSet`,
  `Papers.arxiv-2511.22183.TwoByTwoGolombSumDisjoint`,
  `Papers.arxiv-2511.22183.isFourCycleFree_twoByTwo_cmOfIndexSet`,
  `Papers.arxiv-2511.22183.six_le_egirth_twoByTwo_cmOfIndexSet`,
  `Papers.arxiv-2511.22183.isFourCycleFree_blockParityCheckMatrix_of_twoByTwo`,
  `Papers.arxiv-2511.22183.twoByTwoGolombSumDisjoint_image_two_pow_of_card_two`
* `Papers.arxiv-2511.22183.aeval_circulantShiftMatrix_circulantPoly`,
  `Papers.arxiv-2511.22183.circulantShiftMatrix_pow_self`,
  `Papers.arxiv-2511.22183.aeval_circulantShiftMatrix_apply_eq_row_zero`,
  `Papers.arxiv-2511.22183.aeval_circulantShiftMatrix_eq_zero_iff_dvd`,
  `Papers.arxiv-2511.22183.cmOfIndexSet_pow_two_pow`

## Source correspondence

* `2025-09-01-Block-MDS-LDPC-cdoes-from-PUCM.tex`, lines 527–784:
  * Lines 534–556: motivating $N = 7$ example ($A = I_7 + P_7$ vs. $A^3$), $\mathrm{Index}(a(x))$,
    diagonal shift lines $L_j(a(x))$, $\Delta(M)$, and modular set operations $A + B$, $A - B$.
  * Lines 557–586: Lemma 11, absence of $4$-cycles in a single $\mathrm{CM}(t)$
    and exact girth $g = 2N / \gcd(N, i_2 - i_1) > 4$ for $t = 2$.
  * Lines 587–608: Lemma 12, absence of $4$-cycles between two $\mathrm{CM}(t)$s
    stacked horizontally or vertically.
  * Lines 609–644: Lemma 13, sufficient conditions (i), (ii), (iii) for absence
    of $4$-cycles in a $2 \times 2$ block matrix of $\mathrm{CM}(t)$s.
  * Lines 656–676, 768–784: polynomial-ring isomorphism $\mathbb{F}_q[x]/\langle x^N - 1\rangle$
    with $N \times N$ circulant matrices, Frobenius $2^k$-powers of indicator circulants, and
    $2 \times 2$ condition verification for weight-$2$ binomial sets.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Pointwise Polynomial

namespace Papers.arxiv_2511_22183

/-! ### 1. Index Sets, Circulant Indicator Matrices, Shift Lines, and Modular Difference Sets -/

section IndexSetDefinitions

/-- The first-row indicator vector $a \in R^N$ of an exponent index set $I \subseteq \mathbb{Z}_N$,
taking value $1$ at coordinate $k \in \mathrm{Fin}\ N$ when $(k \bmod N) \in I$ and $0$
otherwise. -/
def indexVec {N : ℕ} (R : Type*) [Zero R] [One R] (I : Finset (ZMod N)) : Fin N → R :=
  fun k ↦ if ((k : ℕ) : ZMod N) ∈ I then 1 else 0

/-- Defining equation for `indexVec`. -/
theorem indexVec_def {N : ℕ} (R : Type*) [Zero R] [One R] (I : Finset (ZMod N)) :
    indexVec R I = fun k : Fin N ↦ if ((k : ℕ) : ZMod N) ∈ I then (1 : R) else 0 := by rfl

/-- Coordinatewise evaluation of `indexVec`. -/
@[simp, grind =]
theorem indexVec_apply {N : ℕ} (R : Type*) [Zero R] [One R] (I : Finset (ZMod N)) (k : Fin N) :
    indexVec R I k = if ((k : ℕ) : ZMod N) ∈ I then 1 else 0 := by rfl

/-- The $N \times N$ row-circulant indicator matrix $\mathrm{CM}(I)$ associated to the polynomial
$\sum_{u \in I} x^u \in R[x]/\langle x^N - 1\rangle$, with first row `indexVec R I`. -/
def cmOfIndexSet {N : ℕ} (R : Type*) [Zero R] [One R] (I : Finset (ZMod N)) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.rowCirculant (indexVec R I)

/-- Defining equation for `cmOfIndexSet`. -/
theorem cmOfIndexSet_def {N : ℕ} (R : Type*) [Zero R] [One R] (I : Finset (ZMod N)) :
    cmOfIndexSet R I = Matrix.rowCirculant (indexVec R I) := by rfl

/-- Entrywise evaluation of `cmOfIndexSet`. -/
@[simp, grind =]
theorem cmOfIndexSet_apply {N : ℕ} (R : Type*) [Zero R] [One R] (I : Finset (ZMod N))
    (r c : Fin N) :
    cmOfIndexSet R I r c = indexVec R I (c - r) := by rfl

/-- The diagonal shift line $L_u = \{(r, c) \in \mathrm{Fin}\ N \times \mathrm{Fin}\ N \mid
c - r \equiv u \pmod{N}\}$ associated to a modular shift $u \in \mathbb{Z}_N$. -/
def shiftLine {N : ℕ} (u : ZMod N) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p : Fin N × Fin N ↦ ((p.2 : ℕ) : ZMod N) - ((p.1 : ℕ) : ZMod N) = u

/-- Defining equation for `shiftLine`. -/
theorem shiftLine_def {N : ℕ} (u : ZMod N) :
    shiftLine u = Finset.univ.filter fun p : Fin N × Fin N ↦
      ((p.2 : ℕ) : ZMod N) - ((p.1 : ℕ) : ZMod N) = u := by rfl

/-- Membership characterization for `shiftLine`. -/
@[simp, grind =]
theorem mem_shiftLine {N : ℕ} {u : ZMod N} {p : Fin N × Fin N} :
    p ∈ shiftLine u ↔ ((p.2 : ℕ) : ZMod N) - ((p.1 : ℕ) : ZMod N) = u := by
  simp [shiftLine]

/-- The finite set of nonzero ordered modular differences
$\Delta(M) = \{u - v \in \mathbb{Z}_N \mid u, v \in M,\, u \neq v\}$ of a subset
$M \subseteq \mathbb{Z}_N$. -/
def modDiffSet {N : ℕ} (M : Finset (ZMod N)) : Finset (ZMod N) :=
  M.offDiag.image fun p ↦ p.1 - p.2

/-- Defining equation for `modDiffSet`. -/
theorem modDiffSet_def {N : ℕ} (M : Finset (ZMod N)) :
    modDiffSet M = M.offDiag.image fun p ↦ p.1 - p.2 := by rfl

/-- Membership characterization for `modDiffSet`. -/
@[simp, grind =]
theorem mem_modDiffSet {N : ℕ} {M : Finset (ZMod N)} {d : ZMod N} :
    d ∈ modDiffSet M ↔ ∃ u ∈ M, ∃ v ∈ M, u ≠ v ∧ u - v = d := by
  simp only [modDiffSet, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  exact ⟨fun ⟨u, v, ⟨hu, hv, huv⟩, hd⟩ ↦ ⟨u, hu, v, hv, huv, hd⟩,
    fun ⟨u, hu, v, hv, huv, hd⟩ ↦ ⟨u, v, ⟨hu, hv, huv⟩, hd⟩⟩

private def finEquivZMod (N : ℕ) [NeZero N] : Fin N ≃ ZMod N where
  toFun k := ((k : ℕ) : ZMod N)
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv k := Fin.ext (ZMod.val_natCast_of_lt k.is_lt)
  right_inv z := ZMod.natCast_zmod_val z

private lemma fin_val_cast_zmod_sub {N : ℕ} (c r : Fin N) :
    (((c - r : Fin N) : ℕ) : ZMod N) = ((c : ℕ) : ZMod N) - ((r : ℕ) : ZMod N) := by
  have : NeZero N := ⟨r.pos.ne'⟩
  have hadd : (((c - r + r : Fin N) : ℕ) : ZMod N) =
      (((c - r : Fin N) : ℕ) : ZMod N) + ((r : ℕ) : ZMod N) := by
    rw [Fin.val_add, ZMod.natCast_mod, Nat.cast_add]
  rw [sub_add_cancel] at hadd
  exact eq_sub_of_add_eq hadd.symm

/-- Over any type with $1 \neq 0$ and $N \ge 1$, the indicator vector `indexVec R I` has circulant
weight $|I|$. -/
theorem isCirculantWeight_indexVec {N : ℕ} [NeZero N] (R : Type*) [Zero R] [One R]
    [DecidableEq R] [NeZero (1 : R)] (I : Finset (ZMod N)) :
    IsCirculantWeight I.card (indexVec R I) := by
  rw [isCirculantWeight_def]
  have hfilter : (Finset.univ.filter fun k : Fin N ↦ indexVec R I k ≠ 0) =
      I.map (finEquivZMod N).symm.toEmbedding := by
    ext k
    simp [indexVec_apply, finEquivZMod]
  rw [hfilter, Finset.card_map]

/-- Explicit modular-difference formula for an entry of `cmOfIndexSet`. -/
theorem cmOfIndexSet_eq_ite {N : ℕ} (R : Type*) [Zero R] [One R]
    (I : Finset (ZMod N)) (r c : Fin N) :
    cmOfIndexSet R I r c = if ((c : ℕ) : ZMod N) - ((r : ℕ) : ZMod N) ∈ I then 1 else 0 := by
  rw [cmOfIndexSet_apply, indexVec_apply, fin_val_cast_zmod_sub]

/-- Over any type with $1 \neq 0$, the $(r, c)$ entry of `cmOfIndexSet R I` is nonzero if and only
if $(c - r \bmod N) \in I$. -/
@[grind =]
theorem cmOfIndexSet_entry_ne_zero_iff {N : ℕ} {R : Type*} [Zero R] [One R]
    [NeZero (1 : R)] (I : Finset (ZMod N)) (r c : Fin N) :
    cmOfIndexSet R I r c ≠ 0 ↔ ((c : ℕ) : ZMod N) - ((r : ℕ) : ZMod N) ∈ I := by
  rw [cmOfIndexSet_eq_ite, ne_eq, ite_eq_right_iff, Classical.not_imp, and_iff_left one_ne_zero]

/-- Over any type with $1 \neq 0$, the $(r, c)$ entry of `cmOfIndexSet R I` is nonzero if and only
if $(r, c)$ belongs to the diagonal shift line `shiftLine u` for some $u \in I$. -/
theorem cmOfIndexSet_entry_ne_zero_iff_mem_shiftLine {N : ℕ} {R : Type*} [Zero R] [One R]
    [NeZero (1 : R)] (I : Finset (ZMod N)) (r c : Fin N) :
    cmOfIndexSet R I r c ≠ 0 ↔ ∃ u ∈ I, (r, c) ∈ shiftLine u := by
  rw [cmOfIndexSet_entry_ne_zero_iff]
  simp only [mem_shiftLine]
  exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hu, hrc⟩ ↦ hrc.symm ▸ hu⟩

/-- The nonzero modular difference set $\Delta(M)$ has full cardinality $|M|(|M| - 1)$ if and only
if $M$ is an $N$-modular Golomb ruler. -/
theorem card_modDiffSet_eq_iff_isModularGolombRuler {N : ℕ} (M : Finset (ZMod N)) :
    (modDiffSet M).card = M.card * (M.card - 1) ↔ IsModularGolombRuler M := by
  have hoff : M.offDiag.card = M.card * (M.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [modDiffSet_def, ← hoff, Finset.card_image_iff, isModularGolombRuler_iff_sub_eq_sub]
  refine ⟨fun hinj a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hne₁ hne₂ hdiff ↦ Prod.mk.inj
    (hinj (Finset.mem_offDiag.mpr ⟨ha₁, hb₁, hne₁⟩)
      (Finset.mem_offDiag.mpr ⟨ha₂, hb₂, hne₂⟩) hdiff),
    fun hgr p₁ hp₁ p₂ hp₂ hdiff ↦ ?_⟩
  rcases Finset.mem_offDiag.mp hp₁ with ⟨ha₁, hb₁, hne₁⟩
  rcases Finset.mem_offDiag.mp hp₂ with ⟨ha₂, hb₂, hne₂⟩
  exact Prod.ext_iff.mpr (hgr p₁.1 ha₁ p₁.2 hb₁ p₂.1 ha₂ p₂.2 hb₂ hne₁ hne₂ hdiff)

/-- Over any type with $1 \neq 0$ and $N \ge 1$, the indicator map `indexVec R` is injective on
`Finset (ZMod N)`. -/
theorem indexVec_injective {N : ℕ} [NeZero N] (R : Type*) [Zero R] [One R]
    [NeZero (1 : R)] : Function.Injective (indexVec R : Finset (ZMod N) → Fin N → R) := by
  intro I₁ I₂ h
  ext z
  have hz := congrFun h ((finEquivZMod N).symm z)
  have hcast : (((finEquivZMod N).symm z : ℕ) : ZMod N) = z := (finEquivZMod N).apply_symm_apply z
  simp only [indexVec_apply, hcast] at hz
  by_cases hz₁ : z ∈ I₁ <;> by_cases hz₂ : z ∈ I₂ <;> simp [hz₁, hz₂] at hz ⊢

/-- Over any ring $R$ of characteristic $2$ with $N \ge 1$, the coordinates of `indexVec R I` sum
to $0$ whenever $|I|$ is even. -/
theorem sum_indexVec_eq_zero_of_even {N : ℕ} [NeZero N] {R : Type*} [Ring R] [CharP R 2]
    {I : Finset (ZMod N)} (hI : Even I.card) :
    ∑ k : Fin N, indexVec R I k = 0 := by
  have hsum : ∑ k : Fin N, indexVec R I k = (I.card : R) := by
    calc ∑ k : Fin N, indexVec R I k = ∑ z : ZMod N, (if z ∈ I then (1 : R) else 0) :=
        Fintype.sum_equiv (finEquivZMod N) (indexVec R I)
          (fun z ↦ if z ∈ I then (1 : R) else 0) fun k ↦ by rw [indexVec_apply]; rfl
      _ = (I.card : R) := by simp
  obtain ⟨m, hm⟩ := hI
  rw [hsum, hm, ← two_mul, Nat.cast_mul, CharP.cast_eq_zero R 2, zero_mul]

/-- Scaling an index set by $c \in \mathbb{Z}_N$ maps its nonzero modular differences into the
$c$-scaled modular differences of the original set. -/
theorem modDiffSet_image_mul_subset {N : ℕ} (c : ZMod N) (M : Finset (ZMod N)) :
    modDiffSet (M.image (c * ·)) ⊆ (modDiffSet M).image (c * ·) := by
  intro d hd
  rw [mem_modDiffSet] at hd
  rcases hd with ⟨_, hu, _, hv, hne, rfl⟩
  rcases Finset.mem_image.mp hu with ⟨u, huM, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨v, hvM, rfl⟩
  exact Finset.mem_image.mpr
    ⟨u - v, mem_modDiffSet.mpr ⟨u, huM, v, hvM, fun h ↦ hne (by rw [h]), rfl⟩, by ring⟩

/-- For distinct elements $u \neq v$ in $\mathbb{Z}_N$, the nonzero modular difference set
$\Delta(\{u, v\})$ consists precisely of $u - v$ and $-(u - v)$. -/
theorem mem_modDiffSet_pair_iff {N : ℕ} {u v x : ZMod N} (huv : u ≠ v) :
    x ∈ modDiffSet ({u, v} : Finset (ZMod N)) ↔ x = u - v ∨ x = -(u - v) := by
  rw [mem_modDiffSet]
  refine ⟨fun ⟨a, ha, b, hb, hab, hx⟩ ↦ ?_, fun h ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (hab rfl)
    · exact Or.inl hx.symm
    · exact Or.inr (by linear_combination -hx)
    · exact False.elim (hab rfl)
  · rcases h with rfl | rfl
    · exact ⟨u, by simp, v, by simp, huv, rfl⟩
    · exact ⟨v, by simp, u, by simp, huv.symm, by ring⟩

/-- For any prime $N > 3$ and any $2$-element subset $S \subseteq \mathbb{Z}_N$, the nonzero
modular difference sets $\Delta(S)$ and $\Delta(2 \cdot S)$ are disjoint. -/
theorem disjoint_modDiffSet_image_two_mul_of_card_two {N : ℕ}
    [hpN : Fact (Nat.Prime N)] (hN3 : 3 < N) {S : Finset (ZMod N)} (hS : S.card = 2) :
    Disjoint (modDiffSet S) (modDiffSet (S.image (2 * ·))) := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hS
  have hduv : u - v ≠ 0 := sub_ne_zero.mpr huv
  have h3_unit : IsUnit (3 : ZMod N) := (ZMod.isUnit_iff_coprime 3 N).mpr
    (Nat.prime_three.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      rcases hpN.out.eq_one_or_self_of_dvd 3 hdvd with h1 | h3 <;> omega)
  rw [Finset.disjoint_left]
  intro d hd₁ hd₂
  obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp (modDiffSet_image_mul_subset 2 {u, v} hd₂)
  rcases (mem_modDiffSet_pair_iff huv).mp hd₁ with h1 | h1 <;>
    rcases (mem_modDiffSet_pair_iff huv).mp hd' with h2 | h2
  · exact hduv (by linear_combination h1 - 2 * h2)
  · exact hduv (h3_unit.mul_left_eq_zero.mp (by linear_combination -h1 + 2 * h2))
  · exact hduv (h3_unit.mul_left_eq_zero.mp (by linear_combination h1 - 2 * h2))
  · exact hduv (by linear_combination -h1 + 2 * h2)

end IndexSetDefinitions

/-! ### 2. Absence of $4$-Cycles in Single, Paired, and $2 \times 2$ Circulant Blocks -/

section FourCycleAvoidance

/-- If $I \subseteq \mathbb{Z}_N$ is an $N$-modular Golomb ruler, then the circulant indicator
matrix `cmOfIndexSet F I` is free of $4$-cycles. -/
theorem isFourCycleFree_cmOfIndexSet_of_isModularGolombRuler {N : ℕ} [NeZero N] {F : Type*}
    [Zero F] [One F] [NeZero (1 : F)] {I : Finset (ZMod N)} (hI : IsModularGolombRuler I) :
    IsFourCycleFree (cmOfIndexSet F I) := by
  rw [isFourCycleFree_def]
  intro r₁ r₂ c₁ c₂ hr hc ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
  rw [cmOfIndexSet_entry_ne_zero_iff] at h₁₁ h₁₂ h₂₁ h₂₂
  have hc_ne : ((c₁ : ℕ) : ZMod N) ≠ ((c₂ : ℕ) : ZMod N) := (finEquivZMod N).injective.ne hc
  rw [isModularGolombRuler_iff_sub_eq_sub] at hI
  have heq := (hI _ h₁₁ _ h₁₂ _ h₂₁ _ h₂₂ (fun h ↦ hc_ne (sub_left_inj.mp h))
    (fun h ↦ hc_ne (sub_left_inj.mp h)) (by ring)).1
  exact hr ((finEquivZMod N).injective
    (by change ((r₁ : ℕ) : ZMod N) = ((r₂ : ℕ) : ZMod N); linear_combination -heq))

/-- If $I \subseteq \mathbb{Z}_N$ is an $N$-modular Golomb ruler, then the Tanner graph of
`cmOfIndexSet F I` has extended girth at least $6$. -/
theorem six_le_egirth_cmOfIndexSet_of_isModularGolombRuler {N : ℕ} [NeZero N] {F : Type*}
    [Zero F] [One F] [NeZero (1 : F)] {I : Finset (ZMod N)} (hI : IsModularGolombRuler I) :
    (6 : ℕ∞) ≤ (tannerGraph (cmOfIndexSet F I)).egirth :=
  (six_le_egirth_tannerGraph_iff_isFourCycleFree _).mpr
    (isFourCycleFree_cmOfIndexSet_of_isModularGolombRuler hI)

/-- For odd $N$, every pair $\{u, v\} \subseteq \mathbb{Z}_N$ is an $N$-modular Golomb ruler. -/
theorem isModularGolombRuler_pair_of_odd {N : ℕ} (hN : Odd N) (u v : ZMod N) :
    IsModularGolombRuler ({u, v} : Finset (ZMod N)) := by
  rw [isModularGolombRuler_iff_sub_eq_sub]
  intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hne₁ hne₂ hdiff
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁ ha₂ hb₂
  have h2_unit : IsUnit (2 : ZMod N) :=
    (ZMod.isUnit_iff_coprime 2 N).mpr (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun hdvd ↦ Nat.not_even_iff_odd.mpr hN (even_iff_two_dvd.mpr hdvd)))
  rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl <;> try exact False.elim (hne₁ rfl)
  · rcases ha₂ with rfl | rfl <;> rcases hb₂ with rfl | rfl <;> try exact False.elim (hne₂ rfl)
    · exact ⟨rfl, rfl⟩
    · exact False.elim (hne₁ (sub_eq_zero.mp
        (h2_unit.mul_left_eq_zero.mp (by linear_combination hdiff))))
  · rcases ha₂ with rfl | rfl <;> rcases hb₂ with rfl | rfl <;> try exact False.elim (hne₂ rfl)
    · exact False.elim (hne₁ (sub_eq_zero.mp
        (h2_unit.mul_left_eq_zero.mp (by linear_combination hdiff))))
    · exact ⟨rfl, rfl⟩

/-- For odd $N$, any circulant matrix `cmOfIndexSet F {u, v}` of row weight at most $2$ is free of
$4$-cycles. -/
theorem isFourCycleFree_cmOfIndexSet_pair_of_odd {N : ℕ} (hN : Odd N) {F : Type*}
    [Zero F] [One F] [NeZero (1 : F)] (u v : ZMod N) :
    IsFourCycleFree (cmOfIndexSet F ({u, v} : Finset (ZMod N))) := by
  have : NeZero N := ⟨hN.pos.ne'⟩
  exact isFourCycleFree_cmOfIndexSet_of_isModularGolombRuler
    (isModularGolombRuler_pair_of_odd hN u v)

/-- For odd $N$, the Tanner graph of `cmOfIndexSet F {u, v}` has extended girth at least $6$. -/
theorem six_le_egirth_cmOfIndexSet_pair_of_odd {N : ℕ} (hN : Odd N) {F : Type*}
    [Zero F] [One F] [NeZero (1 : F)] (u v : ZMod N) :
    (6 : ℕ∞) ≤ (tannerGraph (cmOfIndexSet F ({u, v} : Finset (ZMod N)))).egirth :=
  (six_le_egirth_tannerGraph_iff_isFourCycleFree _).mpr
    (isFourCycleFree_cmOfIndexSet_pair_of_odd hN u v)

/-- Over $\mathbb{F}_2$ with block size $N = 7$, the weight-$2$ circulant matrix
$A = I_7 + P_7 = \mathrm{cmOfIndexSet}\ (\mathrm{ZMod}\ 2)\ \{0, 1\}$ is free of $4$-cycles. -/
theorem isFourCycleFree_cmOfIndexSet_zero_one_fin7 :
    IsFourCycleFree (cmOfIndexSet (ZMod 2) ({0, 1} : Finset (ZMod 7))) :=
  isFourCycleFree_cmOfIndexSet_pair_of_odd ⟨3, rfl⟩ 0 1

/-- Over $\mathbb{F}_2$ with block size $N = 7$, the third power
$A^3 = (I_7 + P_7)^3$ of the weight-$2$ circulant matrix `cmOfIndexSet (ZMod 2) {0, 1}` has column
weight $4$ and contains $4$-cycles (for instance on rows $0, 1$ and columns $1, 2$). -/
theorem not_isFourCycleFree_cmOfIndexSet_zero_one_cube_fin7 :
    ¬ IsFourCycleFree ((cmOfIndexSet (ZMod 2) ({0, 1} : Finset (ZMod 7))) ^ 3) := by
  rw [isFourCycleFree_def]
  intro h4
  apply h4 0 1 1 2 (by decide) (by decide)
  simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_apply, cmOfIndexSet_apply,
    indexVec_apply]
  decide

private def pairStepPerm {N : ℕ} [NeZero N] (u₁ u₂ : ZMod N) : Equiv.Perm (Fin N ⊕ Fin N) where
  toFun
    | Sum.inl r => Sum.inr ((finEquivZMod N).symm (finEquivZMod N r + u₂))
    | Sum.inr c => Sum.inl ((finEquivZMod N).symm (finEquivZMod N c - u₁))
  invFun
    | Sum.inl r => Sum.inr ((finEquivZMod N).symm (finEquivZMod N r + u₁))
    | Sum.inr c => Sum.inl ((finEquivZMod N).symm (finEquivZMod N c - u₂))
  left_inv x := by rcases x with r | c <;> simp
  right_inv x := by rcases x with r | c <;> simp

private lemma pairStepPerm_inl {N : ℕ} [NeZero N] (u₁ u₂ : ZMod N) (r : Fin N) :
    pairStepPerm u₁ u₂ (Sum.inl r) =
      Sum.inr ((finEquivZMod N).symm (finEquivZMod N r + u₂)) := rfl

private lemma pairStepPerm_inr {N : ℕ} [NeZero N] (u₁ u₂ : ZMod N) (c : Fin N) :
    pairStepPerm u₁ u₂ (Sum.inr c) =
      Sum.inl ((finEquivZMod N).symm (finEquivZMod N c - u₁)) := rfl

private lemma pairStepPerm_iterate_two_mul {N : ℕ} [NeZero N] (u₁ u₂ : ZMod N) (k : ℕ) :
    (∀ r : Fin N, ((pairStepPerm u₁ u₂)^[2 * k]) (Sum.inl r) =
      Sum.inl ((finEquivZMod N).symm (finEquivZMod N r + k • (u₂ - u₁)))) ∧
    (∀ c : Fin N, ((pairStepPerm u₁ u₂)^[2 * k]) (Sum.inr c) =
      Sum.inr ((finEquivZMod N).symm (finEquivZMod N c + k • (u₂ - u₁)))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, Function.iterate_add]
    refine ⟨fun r ↦ ?_, fun c ↦ ?_⟩
    · change ((pairStepPerm u₁ u₂)^[2 * k])
        (pairStepPerm u₁ u₂ (pairStepPerm u₁ u₂ (Sum.inl r))) = _
      rw [pairStepPerm_inl, pairStepPerm_inr, Equiv.apply_symm_apply, ih.1]
      congr 2
      rw [Equiv.apply_symm_apply, succ_nsmul']
      ring
    · change ((pairStepPerm u₁ u₂)^[2 * k])
        (pairStepPerm u₁ u₂ (pairStepPerm u₁ u₂ (Sum.inr c))) = _
      rw [pairStepPerm_inr, pairStepPerm_inl, Equiv.apply_symm_apply, ih.2]
      congr 2
      rw [Equiv.apply_symm_apply, succ_nsmul']
      ring

private lemma pairStepPerm_iterate_two_mul_add_one {N : ℕ} [NeZero N] (u₁ u₂ : ZMod N) (k : ℕ) :
    (∀ r : Fin N, ((pairStepPerm u₁ u₂)^[2 * k + 1]) (Sum.inl r) =
      Sum.inr ((finEquivZMod N).symm (finEquivZMod N r + k • (u₂ - u₁) + u₂))) ∧
    (∀ c : Fin N, ((pairStepPerm u₁ u₂)^[2 * k + 1]) (Sum.inr c) =
      Sum.inl ((finEquivZMod N).symm (finEquivZMod N c + k • (u₂ - u₁) - u₁))) := by
  have ih := pairStepPerm_iterate_two_mul u₁ u₂ k
  refine ⟨fun r ↦ ?_, fun c ↦ ?_⟩
  · rw [add_comm (2 * k) 1, Function.iterate_add_apply, Function.iterate_one, ih.1,
      pairStepPerm_inl, Equiv.apply_symm_apply]
  · rw [add_comm (2 * k) 1, Function.iterate_add_apply, Function.iterate_one, ih.2,
      pairStepPerm_inr, Equiv.apply_symm_apply]

private lemma tannerGraph_cmOfIndexSet_pair_adj_iff {N : ℕ} [NeZero N] {F : Type*}
    [Zero F] [One F] [NeZero (1 : F)] (u₁ u₂ : ZMod N) (x y : Fin N ⊕ Fin N) :
    (tannerGraph (cmOfIndexSet F ({u₁, u₂} : Finset (ZMod N)))).Adj x y ↔
      y = pairStepPerm u₁ u₂ x ∨ y = (pairStepPerm u₁ u₂).symm x := by
  rcases x with r | c <;> rcases y with r' | c'
  · simp [pairStepPerm]
  · simp only [tannerGraph_adj_inl_inr, cmOfIndexSet_entry_ne_zero_iff, Finset.mem_insert,
      Finset.mem_singleton, pairStepPerm, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Sum.inr.injEq]
    change finEquivZMod N c' - finEquivZMod N r = u₁ ∨
        finEquivZMod N c' - finEquivZMod N r = u₂ ↔
      c' = (finEquivZMod N).symm (finEquivZMod N r + u₂) ∨
        c' = (finEquivZMod N).symm (finEquivZMod N r + u₁)
    rw [or_comm]
    refine or_congr ?_ ?_ <;>
      exact ⟨fun h ↦ (finEquivZMod N).injective
        (by rw [Equiv.apply_symm_apply, ← h, add_sub_cancel]),
        fun h ↦ by rw [h, Equiv.apply_symm_apply, add_sub_cancel_left]⟩
  · simp only [tannerGraph_adj_inr_inl, cmOfIndexSet_entry_ne_zero_iff, Finset.mem_insert,
      Finset.mem_singleton, pairStepPerm, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Sum.inl.injEq]
    change finEquivZMod N c - finEquivZMod N r' = u₁ ∨
        finEquivZMod N c - finEquivZMod N r' = u₂ ↔
      r' = (finEquivZMod N).symm (finEquivZMod N c - u₁) ∨
        r' = (finEquivZMod N).symm (finEquivZMod N c - u₂)
    refine or_congr ?_ ?_ <;>
      exact ⟨fun h ↦ (finEquivZMod N).injective
        (by rw [Equiv.apply_symm_apply, ← h, sub_sub_cancel]),
        fun h ↦ by rw [h, Equiv.apply_symm_apply, sub_sub_cancel]⟩
  · simp [pairStepPerm]

private lemma three_le_addOrderOf_of_odd {N : ℕ} (hN : Odd N) {d : ZMod N} (hd : d ≠ 0) :
    3 ≤ addOrderOf d := by
  have hN0 : N ≠ 0 := hN.pos.ne'
  have hnsmul : N • d = 0 := by
    rw [nsmul_eq_mul, CharP.cast_eq_zero (ZMod N) N, zero_mul]
  have hdvd : addOrderOf d ∣ N := addOrderOf_dvd_of_nsmul_eq_zero hnsmul
  have hodd : Odd (addOrderOf d) := hN.of_dvd_nat hdvd
  have h0 : addOrderOf d ≠ 0 := fun h ↦ hN0 (zero_dvd_iff.mp (h ▸ hdvd))
  have h1 : addOrderOf d ≠ 1 := fun h ↦ by
    have h1d := addOrderOf_nsmul_eq_zero d
    rw [h, one_nsmul] at h1d
    exact hd h1d
  obtain ⟨k, hk⟩ := hodd
  omega

private lemma pairStepPerm_iterate_eq_self_iff_addOrderOf {N : ℕ} [NeZero N]
    (u₁ u₂ : ZMod N) (L : ℕ) (v : Fin N ⊕ Fin N) :
    ((pairStepPerm u₁ u₂)^[L]) v = v ↔ 2 * addOrderOf (u₂ - u₁) ∣ L := by
  rcases Nat.mod_two_eq_zero_or_one L with h0 | h1
  · have hL : L = 2 * (L / 2) := by omega
    rw [hL]
    rcases v with r | c
    · rw [(pairStepPerm_iterate_two_mul u₁ u₂ (L / 2)).1 r, Sum.inl.injEq,
        (finEquivZMod N).symm_apply_eq, add_eq_left, ← addOrderOf_dvd_iff_nsmul_eq_zero,
        mul_dvd_mul_iff_left (by decide : 2 ≠ 0)]
    · rw [(pairStepPerm_iterate_two_mul u₁ u₂ (L / 2)).2 c, Sum.inr.injEq,
        (finEquivZMod N).symm_apply_eq, add_eq_left, ← addOrderOf_dvd_iff_nsmul_eq_zero,
        mul_dvd_mul_iff_left (by decide : 2 ≠ 0)]
  · have hL : L = 2 * (L / 2) + 1 := by omega
    refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ by
      have : L % 2 = 0 := by rw [hk, mul_assoc]; exact Nat.mul_mod_right 2 _
      omega⟩
    rw [hL] at h
    rcases v with r | c
    · rw [(pairStepPerm_iterate_two_mul_add_one u₁ u₂ (L / 2)).1 r] at h
      nomatch h
    · rw [(pairStepPerm_iterate_two_mul_add_one u₁ u₂ (L / 2)).2 c] at h
      nomatch h

private lemma addOrderOf_sub_natCast_eq_div_gcd {N i₁ i₂ : ℕ} [NeZero N] (hi₁₂ : i₁ < i₂) :
    addOrderOf ((i₂ : ZMod N) - (i₁ : ZMod N)) = N / Nat.gcd N (i₂ - i₁) := by
  apply Nat.dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← Nat.cast_sub (le_of_lt hi₁₂), nsmul_eq_mul,
      ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    set g := Nat.gcd N (i₂ - i₁)
    have hN_eq : (N / g) * g = N := Nat.div_mul_cancel (Nat.gcd_dvd_left N (i₂ - i₁))
    have hd_eq : ((i₂ - i₁) / g) * g = i₂ - i₁ :=
      Nat.div_mul_cancel (Nat.gcd_dvd_right N (i₂ - i₁))
    have hdvd' : (N / g) * g ∣ ((N / g) * ((i₂ - i₁) / g)) * g :=
      mul_dvd_mul_right (dvd_mul_right (N / g) _) g
    rwa [hN_eq, mul_assoc, hd_eq] at hdvd'
  · set k := addOrderOf ((i₂ : ZMod N) - (i₁ : ZMod N))
    have hk0 : k • ((i₂ : ZMod N) - (i₁ : ZMod N)) = 0 := addOrderOf_nsmul_eq_zero _
    rw [← Nat.cast_sub (le_of_lt hi₁₂), nsmul_eq_mul, ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff] at hk0
    set g := Nat.gcd N (i₂ - i₁)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (NeZero.pos N)
    have hcop : Nat.Coprime (N / g) ((i₂ - i₁) / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hN_eq : (N / g) * g = N := Nat.div_mul_cancel (Nat.gcd_dvd_left N (i₂ - i₁))
    have hd_eq : ((i₂ - i₁) / g) * g = i₂ - i₁ :=
      Nat.div_mul_cancel (Nat.gcd_dvd_right N (i₂ - i₁))
    have hdvd' : (N / g) * g ∣ (k * ((i₂ - i₁) / g)) * g := by rwa [hN_eq, mul_assoc, hd_eq]
    exact hcop.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_right hg_pos.ne').mp hdvd')

private lemma walk_end_eq_iterate_of_edges_nodup {α : Type*} {G : SimpleGraph α}
    (τ : Equiv.Perm α) (hadj : ∀ x y, G.Adj x y ↔ y = τ x ∨ y = τ.symm x) :
    ∀ {a b₁ b : α} (hab : G.Adj a b₁) (q : G.Walk b₁ b),
      (SimpleGraph.Walk.cons hab q).edges.Nodup → b₁ = τ a →
      b = (τ^[(SimpleGraph.Walk.cons hab q).length]) a
  | _, _, _, _, .nil, _, hb₁ => by simpa [Function.iterate_one] using hb₁
  | a, b₁, _, _, @SimpleGraph.Walk.cons _ _ _ c _ hbc r, hp, hb₁ => by
    have hne : c ≠ a := fun hca ↦ by
      subst hca
      simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hp
      exact hp.1 (Or.inl Sym2.eq_swap)
    have hc := (hadj b₁ c).mp hbc |>.resolve_right
      fun h2 ↦ hne (by rw [h2, hb₁, Equiv.symm_apply_apply])
    rw [SimpleGraph.Walk.length_cons, Function.iterate_succ_apply, ← hb₁]
    exact walk_end_eq_iterate_of_edges_nodup τ hadj hbc r (List.nodup_cons.mp hp).2 hc

private def permIterWalk {α : Type*} {G : SimpleGraph α} (τ : Equiv.Perm α)
    (hadj : ∀ x : α, G.Adj x (τ x)) : ∀ (k : ℕ) (a : α), G.Walk a ((τ^[k]) a)
  | 0, _ => .nil
  | k + 1, a => .cons (hadj a) (permIterWalk τ hadj k (τ a))

private lemma permIterWalk_length {α : Type*} {G : SimpleGraph α} (τ : Equiv.Perm α)
    (hadj : ∀ x : α, G.Adj x (τ x)) (k : ℕ) (a : α) :
    (permIterWalk τ hadj k a).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change (permIterWalk τ hadj k (τ a)).length + 1 = k + 1
    rw [ih]

private lemma mem_permIterWalk_edges {α : Type*} {G : SimpleGraph α} (τ : Equiv.Perm α)
    (hadj : ∀ x : α, G.Adj x (τ x)) (k : ℕ) (a : α) {e : Sym2 α} :
    e ∈ (permIterWalk τ hadj k a).edges ↔ ∃ j < k, e = s((τ^[j]) a, (τ^[j + 1]) a) := by
  induction k generalizing a with
  | zero => simp [permIterWalk]
  | succ k ih =>
    change e ∈ s(a, τ a) :: (permIterWalk τ hadj k (τ a)).edges ↔ _
    rw [List.mem_cons, ih (τ a)]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, Nat.zero_lt_succ k, rfl⟩
      · refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
        rw [← Function.iterate_succ_apply τ (j + 1) a, ← Function.iterate_succ_apply τ j a]
    · rintro ⟨_ | j, hj, rfl⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨j, Nat.lt_of_succ_lt_succ hj, ?_⟩
        rw [← Function.iterate_succ_apply τ (j + 1) a, ← Function.iterate_succ_apply τ j a]

private lemma permIterWalk_edges_nodup {α : Type*} {G : SimpleGraph α} (τ : Equiv.Perm α)
    (hadj : ∀ x : α, G.Adj x (τ x)) {n : ℕ} (a : α)
    (hinj : ∀ i j, i < n → j < n → (τ^[i]) a = (τ^[j]) a → i = j)
    (h2 : ∀ x : α, (τ^[2]) x ≠ x) :
    ∀ (k s : ℕ), s + k ≤ n → (permIterWalk τ hadj k ((τ^[s]) a)).edges.Nodup
  | 0, _, _ => List.nodup_nil
  | k + 1, s, hsk => by
    change (s((τ^[s]) a, τ ((τ^[s]) a)) ::
      (permIterWalk τ hadj k (τ ((τ^[s]) a))).edges).Nodup
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · rw [mem_permIterWalk_edges]
      rintro ⟨j, hj, heq⟩
      have h1 : (τ^[j]) (τ ((τ^[s]) a)) = (τ^[s + 1 + j]) a := by
        rw [show s + 1 + j = j + (s + 1) by omega, Function.iterate_add_apply,
          Function.iterate_succ_apply' τ s a]
      have h2' : (τ^[j + 1]) (τ ((τ^[s]) a)) = (τ^[s + 1 + j + 1]) a := by
        rw [Function.iterate_succ_apply' τ j, h1, Function.iterate_succ_apply' τ (s + 1 + j) a]
      rw [h1, h2', Sym2.eq_iff] at heq
      rcases heq with ⟨h_eq1, _⟩ | ⟨h_eq1, h_eq2⟩
      · have hs := hinj s (s + 1 + j) (by omega) (by omega) h_eq1
        omega
      · refine h2 ((τ^[s + 1 + j]) a) ?_
        change τ (τ ((τ^[s + 1 + j]) a)) = (τ^[s + 1 + j]) a
        rw [← Function.iterate_succ_apply' τ (s + 1 + j) a, ← h_eq1, h_eq2]
    · rw [← Function.iterate_succ_apply' τ s a]
      exact permIterWalk_edges_nodup τ hadj a hinj h2 k (s + 1) (by omega)

private lemma equiv_iterate_symm_iterate {α : Type*} (σ : Equiv.Perm α) (L : ℕ) (a : α) :
    (σ^[L]) ((σ.symm^[L]) a) = a := by
  induction L generalizing a with
  | zero => rfl
  | succ L ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih (σ.symm a),
      Equiv.apply_symm_apply]

private lemma girth_eq_of_egirth_eq_natCast {α : Type*} {G : SimpleGraph α} {k : ℕ}
    (heg : G.egirth = (k : ℕ∞)) :
    G.girth = k := by
  have hna : ¬ G.IsAcyclic := fun h ↦ ENat.natCast_ne_top k (heg ▸ G.egirth_eq_top.mpr h)
  obtain ⟨_, w, hw, hg⟩ := G.exists_girth_eq_length.mpr hna
  exact le_antisymm
    (ENat.natCast_le_natCast.mp (heg ▸ G.natCast_girth_le_egirth))
    (hg ▸ ENat.natCast_le_natCast.mp (heg ▸ hw.egirth_le_length))

/-- When $N$ is odd and $u_1 \neq u_2$ in $\mathbb{Z}_N$, the Tanner graph of the weight-$2$
circulant matrix `cmOfIndexSet F {u₁, u₂}` has extended girth equal to
$2 \cdot \mathrm{addOrderOf}(u_2 - u_1) > 4$. -/
theorem egirth_tannerGraph_cmOfIndexSet_pair_addOrderOf {N : ℕ} (hN : Odd N)
    (F : Type*) [Zero F] [One F] [NeZero (1 : F)] {u₁ u₂ : ZMod N} (hu : u₁ ≠ u₂) :
    (tannerGraph (cmOfIndexSet F ({u₁, u₂} : Finset (ZMod N)))).egirth =
      ((2 * addOrderOf (u₂ - u₁) : ℕ) : ℕ∞) ∧
    4 < 2 * addOrderOf (u₂ - u₁) := by
  have : NeZero N := ⟨hN.pos.ne'⟩
  set G := tannerGraph (cmOfIndexSet F ({u₁, u₂} : Finset (ZMod N)))
  set m := addOrderOf (u₂ - u₁)
  set σ := pairStepPerm u₁ u₂
  have hm3 : 3 ≤ m := three_le_addOrderOf_of_odd hN (sub_ne_zero.mpr hu.symm)
  refine ⟨le_antisymm ?_ ?_, by omega⟩
  · let a₀ : Fin N ⊕ Fin N := Sum.inl ⟨0, hN.pos⟩
    have hadj_step : ∀ x : Fin N ⊕ Fin N, G.Adj x (σ x) := fun x ↦
      (tannerGraph_cmOfIndexSet_pair_adj_iff u₁ u₂ x (σ x)).mpr (Or.inl rfl)
    have hloop : (σ^[2 * m]) a₀ = a₀ :=
      (pairStepPerm_iterate_eq_self_iff_addOrderOf u₁ u₂ (2 * m) a₀).mpr dvd_rfl
    let w : G.Walk a₀ a₀ := (permIterWalk σ hadj_step (2 * m) a₀).copy rfl hloop
    have hw_len : w.length = 2 * m := by rw [SimpleGraph.Walk.length_copy, permIterWalk_length]
    have hinj : ∀ i j, i < 2 * m → j < 2 * m → (σ^[i]) a₀ = (σ^[j]) a₀ → i = j := by
      intro i j hi hj hij
      wlog hle : i ≤ j generalizing i j
      · exact (this j i hj hi hij.symm (le_of_not_ge hle)).symm
      have hsub : (σ^[j - i]) a₀ = a₀ := by
        have h1 : (σ^[i + (j - i)]) a₀ = (σ^[i]) a₀ := by rw [Nat.add_sub_of_le hle, hij]
        rw [Function.iterate_add_apply] at h1
        exact (σ.injective.iterate i) h1
      obtain ⟨k, hk⟩ :=
        (pairStepPerm_iterate_eq_self_iff_addOrderOf u₁ u₂ (j - i) a₀).mp hsub
      rcases k with _ | k
      · omega
      · change j - i = 2 * m * (k + 1) at hk
        have : 2 * m ≤ 2 * m * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
        omega
    have h2 : ∀ x : Fin N ⊕ Fin N, (σ^[2]) x ≠ x := fun x hx ↦ by
      have hle := Nat.le_of_dvd (by decide : 0 < 2)
        ((pairStepPerm_iterate_eq_self_iff_addOrderOf u₁ u₂ 2 x).mp hx)
      omega
    have hcirc : w.IsCircuit := ⟨⟨by
      rw [SimpleGraph.Walk.edges_copy]
      exact permIterWalk_edges_nodup σ hadj_step a₀ hinj h2 (2 * m) 0 (by omega)⟩,
      fun hnil ↦ by
        have h0 := congrArg SimpleGraph.Walk.length hnil
        change w.length = 0 at h0
        omega⟩
    simpa [hw_len] using hcirc.egirth_le_length
  · rw [SimpleGraph.le_egirth]
    intro a w hw
    rcases w with _ | @⟨_, b₁, _, hab, q⟩
    · exact False.elim (hw.ne_nil rfl)
    · have hadj := tannerGraph_cmOfIndexSet_pair_adj_iff (F := F) u₁ u₂
      have hiter : (σ^[SimpleGraph.Walk.length (.cons hab q)]) a = a := by
        rcases (hadj a b₁).mp hab with hb₁ | hb₁
        · exact (walk_end_eq_iterate_of_edges_nodup σ hadj hab q hw.edges_nodup hb₁).symm
        · have hadj' : ∀ x y, G.Adj x y ↔ y = σ.symm x ∨ y = (σ.symm).symm x :=
            fun x y ↦ (hadj x y).trans or_comm
          have hsymm := walk_end_eq_iterate_of_edges_nodup σ.symm hadj' hab q hw.edges_nodup hb₁
          have happly := congrArg (σ^[SimpleGraph.Walk.length (.cons hab q)]) hsymm
          rwa [equiv_iterate_symm_iterate] at happly
      exact_mod_cast Nat.le_of_dvd (Nat.succ_pos _)
        ((pairStepPerm_iterate_eq_self_iff_addOrderOf u₁ u₂ _ a).mp hiter)

/-- When $N$ is odd and $u_1 \neq u_2$ in $\mathbb{Z}_N$, the Tanner graph of the weight-$2$
circulant matrix `cmOfIndexSet F {u₁, u₂}` has $\mathbb{N}$-valued girth equal to
$2 \cdot \mathrm{addOrderOf}(u_2 - u_1) > 4$. -/
theorem girth_tannerGraph_cmOfIndexSet_pair_addOrderOf {N : ℕ} (hN : Odd N)
    (F : Type*) [Zero F] [One F] [NeZero (1 : F)] {u₁ u₂ : ZMod N} (hu : u₁ ≠ u₂) :
    (tannerGraph (cmOfIndexSet F ({u₁, u₂} : Finset (ZMod N)))).girth =
      2 * addOrderOf (u₂ - u₁) ∧
    4 < 2 * addOrderOf (u₂ - u₁) := by
  obtain ⟨heg, hgt⟩ := egirth_tannerGraph_cmOfIndexSet_pair_addOrderOf hN F hu
  exact ⟨girth_eq_of_egirth_eq_natCast heg, hgt⟩

/-- When $N$ is odd and $i_1 < i_2 < N$, the Tanner graph of the weight-$2$ circulant matrix
`cmOfIndexSet F {(i₁ : ZMod N), (i₂ : ZMod N)}` has extended girth equal to
$\frac{2 N}{\gcd(N, i_2 - i_1)} > 4$. -/
theorem egirth_tannerGraph_cmOfIndexSet_pair_eq {N : ℕ} (hN : Odd N)
    (F : Type*) [Zero F] [One F] [NeZero (1 : F)] {i₁ i₂ : ℕ} (hi₁₂ : i₁ < i₂) (hi₂N : i₂ < N) :
    (tannerGraph (cmOfIndexSet F ({(i₁ : ZMod N), (i₂ : ZMod N)} : Finset (ZMod N)))).egirth =
      ((2 * (N / Nat.gcd N (i₂ - i₁)) : ℕ) : ℕ∞) ∧
    4 < 2 * (N / Nat.gcd N (i₂ - i₁)) := by
  have : NeZero N := ⟨hN.pos.ne'⟩
  have hne : (i₁ : ZMod N) ≠ (i₂ : ZMod N) := fun h ↦ by
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (lt_trans hi₁₂ hi₂N), ZMod.val_natCast_of_lt hi₂N] at hv
    exact ne_of_lt hi₁₂ hv
  rw [← addOrderOf_sub_natCast_eq_div_gcd hi₁₂]
  exact egirth_tannerGraph_cmOfIndexSet_pair_addOrderOf hN F hne

/-- When $N$ is odd and $i_1 < i_2 < N$, the Tanner graph of the weight-$2$ circulant matrix
`cmOfIndexSet F {(i₁ : ZMod N), (i₂ : ZMod N)}` has $\mathbb{N}$-valued girth equal to
$\frac{2 N}{\gcd(N, i_2 - i_1)} > 4$. -/
theorem girth_tannerGraph_cmOfIndexSet_pair_eq {N : ℕ} (hN : Odd N)
    (F : Type*) [Zero F] [One F] [NeZero (1 : F)] {i₁ i₂ : ℕ} (hi₁₂ : i₁ < i₂) (hi₂N : i₂ < N) :
    (tannerGraph (cmOfIndexSet F ({(i₁ : ZMod N), (i₂ : ZMod N)} : Finset (ZMod N)))).girth =
      2 * (N / Nat.gcd N (i₂ - i₁)) ∧
    4 < 2 * (N / Nat.gcd N (i₂ - i₁)) := by
  obtain ⟨heg, hgt⟩ := egirth_tannerGraph_cmOfIndexSet_pair_eq hN F hi₁₂ hi₂N
  exact ⟨girth_eq_of_egirth_eq_natCast heg, hgt⟩

/-- If $I_1, I_2 \subseteq \mathbb{Z}_N$ are $N$-modular Golomb rulers with disjoint nonzero
modular difference sets $\Delta(I_1) \cap \Delta(I_2) = \emptyset$, then the horizontal $1 \times 2$
block matrix $(A_1, A_2)$ of `cmOfIndexSet F I₁` and `cmOfIndexSet F I₂` is free of $4$-cycles. -/
theorem isFourCycleFree_horizontal_two_cmOfIndexSet {N : ℕ} [NeZero N] {F : Type*}
    [Zero F] [One F] [NeZero (1 : F)] {I₁ I₂ : Finset (ZMod N)}
    (hI₁ : IsModularGolombRuler I₁) (hI₂ : IsModularGolombRuler I₂)
    (hdisj : Disjoint (modDiffSet I₁) (modDiffSet I₂)) :
    IsFourCycleFree
      (blockParityCheckMatrix (fun (_ : Fin 1) (j : Fin 2) ↦ cmOfIndexSet F (![I₁, I₂] j))) := by
  rw [isFourCycleFree_def]
  intro ⟨_, r₁⟩ ⟨_, r₂⟩ ⟨j₁, c₁⟩ ⟨j₂, c₂⟩ hr hc ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
  have hr_ne : r₁ ≠ r₂ := fun h ↦ hr (Prod.ext (Subsingleton.elim _ _) h)
  by_cases hj : j₁ = j₂
  · subst hj
    have hc_ne : c₁ ≠ c₂ := fun h ↦ hc (Prod.ext rfl h)
    fin_cases j₁
    · exact isFourCycleFree_cmOfIndexSet_of_isModularGolombRuler hI₁ r₁ r₂ c₁ c₂ hr_ne hc_ne
        ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
    · exact isFourCycleFree_cmOfIndexSet_of_isModularGolombRuler hI₂ r₁ r₂ c₁ c₂ hr_ne hc_ne
        ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
  · simp only [blockParityCheckMatrix_apply, cmOfIndexSet_entry_ne_zero_iff] at h₁₁ h₁₂ h₂₁ h₂₂
    have hr_zmod_ne : ((r₁ : ℕ) : ZMod N) ≠ ((r₂ : ℕ) : ZMod N) :=
      (finEquivZMod N).injective.ne hr_ne
    have hmem₁ : ((r₂ : ℕ) : ZMod N) - ((r₁ : ℕ) : ZMod N) ∈ modDiffSet (![I₁, I₂] j₁) :=
      mem_modDiffSet.mpr ⟨_, h₁₁, _, h₂₁, fun h ↦ hr_zmod_ne (by linear_combination -h), by ring⟩
    have hmem₂ : ((r₂ : ℕ) : ZMod N) - ((r₁ : ℕ) : ZMod N) ∈ modDiffSet (![I₁, I₂] j₂) :=
      mem_modDiffSet.mpr ⟨_, h₁₂, _, h₂₂, fun h ↦ hr_zmod_ne (by linear_combination -h), by ring⟩
    fin_cases j₁ <;> fin_cases j₂
    · exact hj rfl
    · exact Finset.disjoint_left.mp hdisj hmem₁ hmem₂
    · exact Finset.disjoint_left.mp hdisj hmem₂ hmem₁
    · exact hj rfl

/-- If $I_1, I_2 \subseteq \mathbb{Z}_N$ are $N$-modular Golomb rulers with
$\Delta(I_1) \cap \Delta(I_2) = \emptyset$, then the Tanner graph of the horizontal $1 \times 2$
block matrix $(A_1, A_2)$ of `cmOfIndexSet F I₁` and `cmOfIndexSet F I₂` has extended girth at
least $6$. -/
theorem six_le_egirth_horizontal_two_cmOfIndexSet {N : ℕ} [NeZero N] {F : Type*}
    [Zero F] [One F] [NeZero (1 : F)] {I₁ I₂ : Finset (ZMod N)}
    (hI₁ : IsModularGolombRuler I₁) (hI₂ : IsModularGolombRuler I₂)
    (hdisj : Disjoint (modDiffSet I₁) (modDiffSet I₂)) :
    (6 : ℕ∞) ≤
      (tannerGraph
        (blockParityCheckMatrix
          (fun (_ : Fin 1) (j : Fin 2) ↦ cmOfIndexSet F (![I₁, I₂] j)))).egirth :=
  (six_le_egirth_tannerGraph_iff_isFourCycleFree _).mpr
    (isFourCycleFree_horizontal_two_cmOfIndexSet hI₁ hI₂ hdisj)

/-- If $I_1, I_2 \subseteq \mathbb{Z}_N$ are $N$-modular Golomb rulers with disjoint nonzero
modular difference sets $\Delta(I_1) \cap \Delta(I_2) = \emptyset$, then the vertical $2 \times 1$
block matrix $(A_1^\top, A_2^\top)^\top$ of `cmOfIndexSet F I₁` and `cmOfIndexSet F I₂` is free of
$4$-cycles. -/
theorem isFourCycleFree_vertical_two_cmOfIndexSet {N : ℕ} [NeZero N] {F : Type*}
    [Zero F] [One F] [NeZero (1 : F)] {I₁ I₂ : Finset (ZMod N)}
    (hI₁ : IsModularGolombRuler I₁) (hI₂ : IsModularGolombRuler I₂)
    (hdisj : Disjoint (modDiffSet I₁) (modDiffSet I₂)) :
    IsFourCycleFree
      (blockParityCheckMatrix (fun (i : Fin 2) (_ : Fin 1) ↦ cmOfIndexSet F (![I₁, I₂] i))) := by
  rw [isFourCycleFree_def]
  intro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ ⟨_, c₁⟩ ⟨_, c₂⟩ hr hc ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
  have hc_ne : c₁ ≠ c₂ := fun h ↦ hc (Prod.ext (Subsingleton.elim _ _) h)
  by_cases hi : i₁ = i₂
  · subst hi
    have hr_ne : r₁ ≠ r₂ := fun h ↦ hr (Prod.ext rfl h)
    fin_cases i₁
    · exact isFourCycleFree_cmOfIndexSet_of_isModularGolombRuler hI₁ r₁ r₂ c₁ c₂ hr_ne hc_ne
        ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
    · exact isFourCycleFree_cmOfIndexSet_of_isModularGolombRuler hI₂ r₁ r₂ c₁ c₂ hr_ne hc_ne
        ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
  · simp only [blockParityCheckMatrix_apply, cmOfIndexSet_entry_ne_zero_iff] at h₁₁ h₁₂ h₂₁ h₂₂
    have hc_zmod_ne : ((c₁ : ℕ) : ZMod N) ≠ ((c₂ : ℕ) : ZMod N) :=
      (finEquivZMod N).injective.ne hc_ne
    have hmem₁ : ((c₁ : ℕ) : ZMod N) - ((c₂ : ℕ) : ZMod N) ∈ modDiffSet (![I₁, I₂] i₁) :=
      mem_modDiffSet.mpr ⟨_, h₁₁, _, h₁₂, fun h ↦ hc_zmod_ne (sub_left_inj.mp h), by ring⟩
    have hmem₂ : ((c₁ : ℕ) : ZMod N) - ((c₂ : ℕ) : ZMod N) ∈ modDiffSet (![I₁, I₂] i₂) :=
      mem_modDiffSet.mpr ⟨_, h₂₁, _, h₂₂, fun h ↦ hc_zmod_ne (sub_left_inj.mp h), by ring⟩
    fin_cases i₁ <;> fin_cases i₂
    · exact hi rfl
    · exact Finset.disjoint_left.mp hdisj hmem₁ hmem₂
    · exact Finset.disjoint_left.mp hdisj hmem₂ hmem₁
    · exact hi rfl

/-- If $I_1, I_2 \subseteq \mathbb{Z}_N$ are $N$-modular Golomb rulers with
$\Delta(I_1) \cap \Delta(I_2) = \emptyset$, then the Tanner graph of the vertical $2 \times 1$
block matrix $(A_1^\top, A_2^\top)^\top$ of `cmOfIndexSet F I₁` and `cmOfIndexSet F I₂` has
extended girth at least $6$. -/
theorem six_le_egirth_vertical_two_cmOfIndexSet {N : ℕ} [NeZero N] {F : Type*}
    [Zero F] [One F] [NeZero (1 : F)] {I₁ I₂ : Finset (ZMod N)}
    (hI₁ : IsModularGolombRuler I₁) (hI₂ : IsModularGolombRuler I₂)
    (hdisj : Disjoint (modDiffSet I₁) (modDiffSet I₂)) :
    (6 : ℕ∞) ≤
      (tannerGraph
        (blockParityCheckMatrix
          (fun (i : Fin 2) (_ : Fin 1) ↦ cmOfIndexSet F (![I₁, I₂] i)))).egirth :=
  (six_le_egirth_tannerGraph_iff_isFourCycleFree _).mpr
    (isFourCycleFree_vertical_two_cmOfIndexSet hI₁ hI₂ hdisj)

/-- Three-part Golomb-ruler, row/column difference-disjointness, and cross-diagonal sumset
disjointness condition for four exponent index sets $I_{1,1}, I_{1,2}, I_{2,1}, I_{2,2} \subseteq
\mathbb{Z}_N$:
1. Each of $I_{1,1}, I_{1,2}, I_{2,1}, I_{2,2}$ is an $N$-modular Golomb ruler;
2. Vertically $\Delta(I_{1,1}) \cap \Delta(I_{2,1}) = \Delta(I_{1,2}) \cap \Delta(I_{2,2}) =
   \emptyset$ and horizontally $\Delta(I_{1,1}) \cap \Delta(I_{1,2}) =
   \Delta(I_{2,1}) \cap \Delta(I_{2,2}) = \emptyset$;
3. $0 \notin (I_{1,1} + I_{2,2}) - (I_{1,2} + I_{2,1})$. -/
def TwoByTwoGolombSumDisjoint {N : ℕ} (I₁₁ I₁₂ I₂₁ I₂₂ : Finset (ZMod N)) : Prop :=
  (IsModularGolombRuler I₁₁ ∧ IsModularGolombRuler I₁₂ ∧
    IsModularGolombRuler I₂₁ ∧ IsModularGolombRuler I₂₂) ∧
  (Disjoint (modDiffSet I₁₁) (modDiffSet I₂₁) ∧
    Disjoint (modDiffSet I₁₂) (modDiffSet I₂₂) ∧
    Disjoint (modDiffSet I₁₁) (modDiffSet I₁₂) ∧
    Disjoint (modDiffSet I₂₁) (modDiffSet I₂₂)) ∧
  (0 : ZMod N) ∉ (I₁₁ + I₂₂) - (I₁₂ + I₂₁)

/-- Defining equation for `TwoByTwoGolombSumDisjoint`. -/
theorem twoByTwoGolombSumDisjoint_def {N : ℕ} (I₁₁ I₁₂ I₂₁ I₂₂ : Finset (ZMod N)) :
    TwoByTwoGolombSumDisjoint I₁₁ I₁₂ I₂₁ I₂₂ ↔
      (IsModularGolombRuler I₁₁ ∧ IsModularGolombRuler I₁₂ ∧
        IsModularGolombRuler I₂₁ ∧ IsModularGolombRuler I₂₂) ∧
      (Disjoint (modDiffSet I₁₁) (modDiffSet I₂₁) ∧
        Disjoint (modDiffSet I₁₂) (modDiffSet I₂₂) ∧
        Disjoint (modDiffSet I₁₁) (modDiffSet I₁₂) ∧
        Disjoint (modDiffSet I₂₁) (modDiffSet I₂₂)) ∧
      (0 : ZMod N) ∉ (I₁₁ + I₂₂) - (I₁₂ + I₂₁) := by rfl

/-- Unfolding `TwoByTwoGolombSumDisjoint`. -/
@[simp, grind =]
theorem twoByTwoGolombSumDisjoint_iff {N : ℕ} {I₁₁ I₁₂ I₂₁ I₂₂ : Finset (ZMod N)} :
    TwoByTwoGolombSumDisjoint I₁₁ I₁₂ I₂₁ I₂₂ ↔
      (IsModularGolombRuler I₁₁ ∧ IsModularGolombRuler I₁₂ ∧
        IsModularGolombRuler I₂₁ ∧ IsModularGolombRuler I₂₂) ∧
      (Disjoint (modDiffSet I₁₁) (modDiffSet I₂₁) ∧
        Disjoint (modDiffSet I₁₂) (modDiffSet I₂₂) ∧
        Disjoint (modDiffSet I₁₁) (modDiffSet I₁₂) ∧
        Disjoint (modDiffSet I₂₁) (modDiffSet I₂₂)) ∧
      (0 : ZMod N) ∉ (I₁₁ + I₂₂) - (I₁₂ + I₂₁) := by rfl

/-- If $I_{1,1}, I_{1,2}, I_{2,1}, I_{2,2} \subseteq \mathbb{Z}_N$ satisfy
`TwoByTwoGolombSumDisjoint`, then the $2 \times 2$ block matrix of circulant matrices
`cmOfIndexSet F I_{i, j}` is free of $4$-cycles. -/
theorem isFourCycleFree_twoByTwo_cmOfIndexSet {N : ℕ} [NeZero N] {F : Type*}
    [Zero F] [One F] [NeZero (1 : F)] {I₁₁ I₁₂ I₂₁ I₂₂ : Finset (ZMod N)}
    (hcond : TwoByTwoGolombSumDisjoint I₁₁ I₁₂ I₂₁ I₂₂) :
    IsFourCycleFree
      (blockParityCheckMatrix
        (fun (i j : Fin 2) ↦ cmOfIndexSet F (Matrix.of ![![I₁₁, I₁₂], ![I₂₁, I₂₂]] i j))) := by
  rcases hcond with ⟨⟨hG₁₁, hG₁₂, hG₂₁, hG₂₂⟩, ⟨hV₁, hV₂, hH₁, hH₂⟩, h0⟩
  rw [isFourCycleFree_def]
  intro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ ⟨j₁, c₁⟩ ⟨j₂, c₂⟩ hr hc ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
  simp only [blockParityCheckMatrix_apply] at h₁₁ h₁₂ h₂₁ h₂₂
  by_cases hi : i₁ = i₂
  · subst hi
    fin_cases i₁
    · exact isFourCycleFree_horizontal_two_cmOfIndexSet hG₁₁ hG₁₂ hH₁ (0, r₁) (0, r₂) (j₁, c₁)
        (j₂, c₂) (fun h ↦ hr (Prod.ext rfl (Prod.mk.inj h).2)) hc ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
    · exact isFourCycleFree_horizontal_two_cmOfIndexSet hG₂₁ hG₂₂ hH₂ (0, r₁) (0, r₂) (j₁, c₁)
        (j₂, c₂) (fun h ↦ hr (Prod.ext rfl (Prod.mk.inj h).2)) hc ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
  · by_cases hj : j₁ = j₂
    · subst hj
      fin_cases j₁
      · exact isFourCycleFree_vertical_two_cmOfIndexSet hG₁₁ hG₂₁ hV₁ (i₁, r₁) (i₂, r₂) (0, c₁)
          (0, c₂) hr (fun h ↦ hc (Prod.ext rfl (Prod.mk.inj h).2))
          ⟨by fin_cases i₁ <;> exact h₁₁, by fin_cases i₁ <;> exact h₁₂,
           by fin_cases i₂ <;> exact h₂₁, by fin_cases i₂ <;> exact h₂₂⟩
      · exact isFourCycleFree_vertical_two_cmOfIndexSet hG₁₂ hG₂₂ hV₂ (i₁, r₁) (i₂, r₂) (0, c₁)
          (0, c₂) hr (fun h ↦ hc (Prod.ext rfl (Prod.mk.inj h).2))
          ⟨by fin_cases i₁ <;> exact h₁₁, by fin_cases i₁ <;> exact h₁₂,
           by fin_cases i₂ <;> exact h₂₁, by fin_cases i₂ <;> exact h₂₂⟩
    · rw [cmOfIndexSet_entry_ne_zero_iff] at h₁₁ h₁₂ h₂₁ h₂₂
      apply h0
      rw [Finset.mem_sub]
      fin_cases i₁ <;> fin_cases i₂ <;> try exact False.elim (hi rfl)
      · fin_cases j₁ <;> fin_cases j₂ <;> try exact False.elim (hj rfl)
        · exact ⟨_, Finset.add_mem_add h₁₁ h₂₂,
            _, Finset.add_mem_add h₁₂ h₂₁, by ring⟩
        · exact ⟨_, Finset.add_mem_add h₁₂ h₂₁,
            _, Finset.add_mem_add h₁₁ h₂₂, by ring⟩
      · fin_cases j₁ <;> fin_cases j₂ <;> try exact False.elim (hj rfl)
        · exact ⟨_, Finset.add_mem_add h₂₁ h₁₂,
            _, Finset.add_mem_add h₂₂ h₁₁, by ring⟩
        · exact ⟨_, Finset.add_mem_add h₂₂ h₁₁,
            _, Finset.add_mem_add h₂₁ h₁₂, by ring⟩

/-- If $I_{1,1}, I_{1,2}, I_{2,1}, I_{2,2} \subseteq \mathbb{Z}_N$ satisfy
`TwoByTwoGolombSumDisjoint`, then the Tanner graph of the $2 \times 2$ block matrix of circulant
matrices `cmOfIndexSet F I_{i, j}` has extended girth at least $6$. -/
theorem six_le_egirth_twoByTwo_cmOfIndexSet {N : ℕ} [NeZero N] {F : Type*}
    [Zero F] [One F] [NeZero (1 : F)] {I₁₁ I₁₂ I₂₁ I₂₂ : Finset (ZMod N)}
    (hcond : TwoByTwoGolombSumDisjoint I₁₁ I₁₂ I₂₁ I₂₂) :
    (6 : ℕ∞) ≤
      (tannerGraph
        (blockParityCheckMatrix
          (fun (i j : Fin 2) ↦
            cmOfIndexSet F (Matrix.of ![![I₁₁, I₁₂], ![I₂₁, I₂₂]] i j)))).egirth :=
  (six_le_egirth_tannerGraph_iff_isFourCycleFree _).mpr
    (isFourCycleFree_twoByTwo_cmOfIndexSet hcond)

/-- For $1 < r$ and $1 < m$, if every $2 \times 2$ subarray of an $r \times m$ grid of index sets
$B : \mathrm{Fin}\ r \to \mathrm{Fin}\ m \to \mathrm{Finset}(\mathbb{Z}_N)$ satisfies
`TwoByTwoGolombSumDisjoint`, then the full $r \times m$ block parity-check matrix of circulant
blocks `cmOfIndexSet F (B i j)` is free of $4$-cycles. -/
theorem isFourCycleFree_blockParityCheckMatrix_of_twoByTwo {r m N : ℕ} [NeZero N]
    {F : Type*} [Zero F] [One F] [NeZero (1 : F)]
    (hr : 1 < r) (hm : 1 < m) (B : Fin r → Fin m → Finset (ZMod N))
    (h22 : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
      TwoByTwoGolombSumDisjoint (B i₁ j₁) (B i₁ j₂) (B i₂ j₁) (B i₂ j₂)) :
    IsFourCycleFree (blockParityCheckMatrix (fun i j ↦ cmOfIndexSet F (B i j))) := by
  have hex_i : ∀ i : Fin r, ∃ i' : Fin r, i ≠ i' := fun i ↦
    if h0 : i = ⟨0, by omega⟩ then ⟨⟨1, hr⟩, by rw [h0]; exact Fin.ne_of_val_ne Nat.zero_ne_one⟩
    else ⟨⟨0, by omega⟩, h0⟩
  have hex_j : ∀ j : Fin m, ∃ j' : Fin m, j ≠ j' := fun j ↦
    if h0 : j = ⟨0, by omega⟩ then ⟨⟨1, hm⟩, by rw [h0]; exact Fin.ne_of_val_ne Nat.zero_ne_one⟩
    else ⟨⟨0, by omega⟩, h0⟩
  rw [isFourCycleFree_def]
  intro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ ⟨j₁, c₁⟩ ⟨j₂, c₂⟩ hrow hcol ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
  simp only [blockParityCheckMatrix_apply] at h₁₁ h₁₂ h₂₁ h₂₂
  by_cases hi : i₁ = i₂
  · subst hi
    have hr_ne : r₁ ≠ r₂ := fun h ↦ hrow (Prod.ext rfl h)
    obtain ⟨i', hi'⟩ := hex_i i₁
    by_cases hj : j₁ = j₂
    · subst hj
      have hc_ne : c₁ ≠ c₂ := fun h ↦ hcol (Prod.ext rfl h)
      obtain ⟨j', hj'⟩ := hex_j j₁
      exact isFourCycleFree_cmOfIndexSet_of_isModularGolombRuler
        (h22 i₁ i' hi' j₁ j' hj').1.1 r₁ r₂ c₁ c₂ hr_ne hc_ne ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
    · have hcond := h22 i₁ i' hi' j₁ j₂ hj
      exact isFourCycleFree_horizontal_two_cmOfIndexSet hcond.1.1 hcond.1.2.1 hcond.2.1.2.2.1
        (0, r₁) (0, r₂) (0, c₁) (1, c₂)
        (fun h ↦ hr_ne (Prod.mk.inj h).2) (fun h ↦ Fin.zero_ne_one (Prod.mk.inj h).1)
        ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
  · by_cases hj : j₁ = j₂
    · subst hj
      have hc_ne : c₁ ≠ c₂ := fun h ↦ hcol (Prod.ext rfl h)
      obtain ⟨j', hj'⟩ := hex_j j₁
      have hcond := h22 i₁ i₂ hi j₁ j' hj'
      exact isFourCycleFree_vertical_two_cmOfIndexSet hcond.1.1 hcond.1.2.2.1 hcond.2.1.1
        (0, r₁) (1, r₂) (0, c₁) (0, c₂)
        (fun h ↦ Fin.zero_ne_one (Prod.mk.inj h).1) (fun h ↦ hc_ne (Prod.mk.inj h).2)
        ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩
    · exact isFourCycleFree_twoByTwo_cmOfIndexSet (h22 i₁ i₂ hi j₁ j₂ hj)
        (0, r₁) (1, r₂) (0, c₁) (1, c₂)
        (fun h ↦ Fin.zero_ne_one (Prod.mk.inj h).1) (fun h ↦ Fin.zero_ne_one (Prod.mk.inj h).1)
        ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩

/-- For prime $N > 3$ and a family $I : \mathrm{Fin}\ m \to \mathrm{Finset}(\mathbb{Z}_N)$ of
$2$-element index sets satisfying $\Delta(I_{j_1}) \cap \Delta(I_{j_2}) = \emptyset$ and
$0 \notin (I_{j_1} + 2 \cdot I_{j_2}) - (I_{j_2} + 2 \cdot I_{j_1})$ whenever $j_1 < j_2$, every
pair of distinct block rows $i_1 \neq i_2 \in \mathrm{Fin}\ 2$ and distinct block columns
$j_1 \neq j_2 \in \mathrm{Fin}\ m$ satisfies `TwoByTwoGolombSumDisjoint` on the $2^{i_a}$-scaled
index sets. -/
theorem twoByTwoGolombSumDisjoint_image_two_pow_of_card_two {N m : ℕ}
    [hpN : Fact (Nat.Prime N)] (hN3 : 3 < N) (I : Fin m → Finset (ZMod N))
    (hcard : ∀ j : Fin m, (I j).card = 2)
    (hdisj : ∀ j₁ j₂ : Fin m, j₁ < j₂ → Disjoint (modDiffSet (I j₁)) (modDiffSet (I j₂)))
    (hcond3 : ∀ j₁ j₂ : Fin m, j₁ < j₂ →
      (0 : ZMod N) ∉ (I j₁ + (I j₂).image (2 * ·)) - (I j₂ + (I j₁).image (2 * ·)))
    {i₁ i₂ : Fin 2} (hi : i₁ ≠ i₂) {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂) :
    TwoByTwoGolombSumDisjoint
      ((I j₁).image fun x ↦ (2 ^ (i₁ : ℕ) : ZMod N) * x)
      ((I j₂).image fun x ↦ (2 ^ (i₁ : ℕ) : ZMod N) * x)
      ((I j₁).image fun x ↦ (2 ^ (i₂ : ℕ) : ZMod N) * x)
      ((I j₂).image fun x ↦ (2 ^ (i₂ : ℕ) : ZMod N) * x) := by
  have hN_odd : Odd N := hpN.out.odd_of_ne_two (by omega)
  have hcop : Nat.Coprime 2 N := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun hdvd ↦ Nat.not_even_iff_odd.mpr hN_odd (even_iff_two_dvd.mpr hdvd))
  have h2_inj : Function.Injective (fun x : ZMod N ↦ (2 : ZMod N) * x) :=
    fun _ _ h ↦ ((ZMod.isUnit_iff_coprime 2 N).mpr hcop).mul_right_inj.mp h
  have hGR : ∀ S : Finset (ZMod N), S.card = 2 → IsModularGolombRuler S := fun S hS ↦ by
    obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp hS
    exact isModularGolombRuler_pair_of_odd hN_odd u v
  have hdisj_symm : ∀ a b : Fin m, a ≠ b → Disjoint (modDiffSet (I a)) (modDiffSet (I b)) :=
    fun a b hab ↦ (lt_or_gt_of_ne hab).elim (hdisj a b) fun hgt ↦ (hdisj b a hgt).symm
  have hdisj_img : ∀ a b : Fin m, a ≠ b →
      Disjoint (modDiffSet ((I a).image (2 * ·))) (modDiffSet ((I b).image (2 * ·))) := by
    intro a b hab; rw [Finset.disjoint_left]; intro d hd₁ hd₂
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp (modDiffSet_image_mul_subset 2 (I a) hd₁)
    obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp (modDiffSet_image_mul_subset 2 (I b) hd₂)
    exact Finset.disjoint_left.mp (hdisj_symm a b hab) hx₁ (h2_inj heq ▸ hx₂)
  have hcond3_symm : ∀ a b : Fin m, a ≠ b →
      (0 : ZMod N) ∉ (I a + (I b).image (2 * ·)) - (I b + (I a).image (2 * ·)) := fun a b hab ↦
    (lt_or_gt_of_ne hab).elim (hcond3 a b) fun hgt h0 ↦
      hcond3 b a hgt (Finset.zero_mem_sub_iff.mpr fun hdisj ↦
        (Finset.zero_mem_sub_iff.mp h0) hdisj.symm)
  have himg0 : ∀ J : Finset (ZMod N),
      J.image (fun x ↦ (2 ^ (0 : ℕ) : ZMod N) * x) = J := fun J ↦ by ext x; simp
  have himg1 : ∀ J : Finset (ZMod N),
      J.image (fun x ↦ (2 ^ (1 : ℕ) : ZMod N) * x) = J.image (2 * ·) := fun J ↦ by ext x; simp
  have hcard_img : ∀ j : Fin m, ((I j).image (2 * ·)).card = 2 := fun j ↦ by
    rw [Finset.card_image_of_injective _ h2_inj, hcard j]
  fin_cases i₁ <;> fin_cases i₂ <;> try exact False.elim (hi rfl)
  · change TwoByTwoGolombSumDisjoint
      ((I j₁).image fun x ↦ (2 ^ (0 : ℕ) : ZMod N) * x)
      ((I j₂).image fun x ↦ (2 ^ (0 : ℕ) : ZMod N) * x)
      ((I j₁).image fun x ↦ (2 ^ (1 : ℕ) : ZMod N) * x)
      ((I j₂).image fun x ↦ (2 ^ (1 : ℕ) : ZMod N) * x)
    rw [himg0, himg0, himg1, himg1, twoByTwoGolombSumDisjoint_def]
    exact ⟨⟨hGR _ (hcard j₁), hGR _ (hcard j₂),
      hGR _ (hcard_img j₁), hGR _ (hcard_img j₂)⟩,
      ⟨disjoint_modDiffSet_image_two_mul_of_card_two hN3 (hcard j₁),
       disjoint_modDiffSet_image_two_mul_of_card_two hN3 (hcard j₂),
       hdisj_symm j₁ j₂ hj, hdisj_img j₁ j₂ hj⟩,
      hcond3_symm j₁ j₂ hj⟩
  · change TwoByTwoGolombSumDisjoint
      ((I j₁).image fun x ↦ (2 ^ (1 : ℕ) : ZMod N) * x)
      ((I j₂).image fun x ↦ (2 ^ (1 : ℕ) : ZMod N) * x)
      ((I j₁).image fun x ↦ (2 ^ (0 : ℕ) : ZMod N) * x)
      ((I j₂).image fun x ↦ (2 ^ (0 : ℕ) : ZMod N) * x)
    rw [himg0, himg0, himg1, himg1, twoByTwoGolombSumDisjoint_def]
    refine ⟨⟨hGR _ (hcard_img j₁), hGR _ (hcard_img j₂),
      hGR _ (hcard j₁), hGR _ (hcard j₂)⟩,
      ⟨(disjoint_modDiffSet_image_two_mul_of_card_two hN3 (hcard j₁)).symm,
       (disjoint_modDiffSet_image_two_mul_of_card_two hN3 (hcard j₂)).symm,
       hdisj_img j₁ j₂ hj, hdisj_symm j₁ j₂ hj⟩, ?_⟩
    rw [add_comm ((I j₁).image (2 * ·)) (I j₂),
      add_comm ((I j₂).image (2 * ·)) (I j₁)]
    exact hcond3_symm j₂ j₁ hj.symm

end FourCycleAvoidance

/-! ### 3. Circulant Shift Polynomial Evaluation and Frobenius Powers of Indicator Circulants -/

section CirculantShiftAndFrobeniusPowers

/-- Evaluating `Matrix.circulantPoly a` at `circulantShiftMatrix N R` recovers the row-circulant
matrix `Matrix.rowCirculant a`. -/
theorem aeval_circulantShiftMatrix_circulantPoly {N : ℕ} [NeZero N] {R : Type*} [CommSemiring R]
    (a : Fin N → R) :
    Polynomial.aeval (circulantShiftMatrix N R) (Matrix.circulantPoly a) =
      Matrix.rowCirculant a := by
  rw [Matrix.circulantPoly_def, map_sum, rowCirculant_eq_sum_circulantShiftMatrix_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Algebra.smul_def]

/-- The $N$-th power of `circulantShiftMatrix N R` is the $N \times N$ identity matrix. -/
@[simp]
theorem circulantShiftMatrix_pow_self (N : ℕ) [NeZero N] (R : Type*) [Semiring R] :
    (circulantShiftMatrix N R) ^ N = 1 := by
  rw [circulantShiftMatrix_pow, show Fin.ofNat N N = 0 from Fin.ext (Nat.mod_self N),
    Matrix.rowCirculant_single_one]

private lemma aeval_circulantShiftMatrix_X_pow_sub_one (N : ℕ) [NeZero N] (R : Type*)
    [CommRing R] :
    Polynomial.aeval (circulantShiftMatrix N R) (Polynomial.X ^ N - 1 : R[X]) = 0 := by
  rw [map_sub, map_pow, Polynomial.aeval_X, map_one, circulantShiftMatrix_pow_self, sub_self]

/-- Every polynomial in `circulantShiftMatrix N R` is row-circulant: its $(r, c)$ entry equals its
$(0, c - r)$ entry. -/
theorem aeval_circulantShiftMatrix_apply_eq_row_zero {N : ℕ} [NeZero N] {R : Type*}
    [CommSemiring R] (p : R[X]) (r c : Fin N) :
    (Polynomial.aeval (circulantShiftMatrix N R) p) r c =
      (Polynomial.aeval (circulantShiftMatrix N R) p) 0 (c - r) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    simp [Polynomial.aeval_monomial, ← Algebra.smul_def, circulantShiftMatrix_pow]

private lemma poly_eq_circulantPoly_of_natDegree_lt {N : ℕ} {R : Type*} [Semiring R]
    {r : R[X]} (hr : r.natDegree < N) :
    r = Matrix.circulantPoly (fun k : Fin N ↦ r.coeff (k : ℕ)) := by
  ext m
  rw [Matrix.coeff_circulantPoly]
  split_ifs with hm
  · rfl
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hr (not_lt.mp hm))

/-- Over any field $F$, a polynomial $p \in F[X]$ evaluates to the zero matrix at
`circulantShiftMatrix N F` if and only if $X^N - 1$ divides $p$. -/
theorem aeval_circulantShiftMatrix_eq_zero_iff_dvd {N : ℕ} [NeZero N] {F : Type*} [Field F]
    (p : F[X]) :
    Polynomial.aeval (circulantShiftMatrix N F) p = 0 ↔ (Polynomial.X ^ N - 1 : F[X]) ∣ p := by
  refine ⟨fun h0 ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · set P : F[X] := Polynomial.X ^ N - 1
    have hP_monic : P.Monic := by
      simpa only [Polynomial.C_1] using Polynomial.monic_X_pow_sub_C (1 : F) (NeZero.ne N)
    have hP_deg : P.natDegree = N := by
      simpa only [Polynomial.C_1] using Polynomial.natDegree_X_pow_sub_C (n := N) (a := (1 : F))
    set r : F[X] := p %ₘ P
    have hr_deg : r.natDegree < N := by
      by_cases hr0 : r = 0
      · rw [hr0, Polynomial.natDegree_zero]
        exact NeZero.pos N
      · rw [← hP_deg]
        exact Polynomial.natDegree_lt_natDegree hr0 (Polynomial.degree_modByMonic_lt p hP_monic)
    have haeval_r : Polynomial.aeval (circulantShiftMatrix N F) r = 0 := by
      have h1 := congrArg (Polynomial.aeval (circulantShiftMatrix N F))
        (Polynomial.modByMonic_add_div p P)
      rwa [map_add, map_mul, aeval_circulantShiftMatrix_X_pow_sub_one, zero_mul, add_zero, h0] at h1
    have hr_eq := poly_eq_circulantPoly_of_natDegree_lt hr_deg
    rw [hr_eq, aeval_circulantShiftMatrix_circulantPoly] at haeval_r
    have hcoeff : (fun k : Fin N ↦ r.coeff (k : ℕ)) = 0 :=
      Matrix.rowCirculant_injective (haeval_r.trans Matrix.rowCirculant_zero.symm)
    have hr0 : r = 0 := by rw [hr_eq, hcoeff, Matrix.circulantPoly_zero]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hP_monic).mp hr0
  · rw [hq, map_mul, aeval_circulantShiftMatrix_X_pow_sub_one, zero_mul]

/-- Over any commutative ring $F$ of characteristic $2$, when $N$ is odd, the $2^k$-th power of
`cmOfIndexSet F I` equals `cmOfIndexSet F (I.image fun x ↦ (2 ^ k : ZMod N) * x)`. -/
theorem cmOfIndexSet_pow_two_pow {N : ℕ} (hN : Odd N) (F : Type*)
    [CommRing F] [CharP F 2] (I : Finset (ZMod N)) (k : ℕ) :
    (cmOfIndexSet F I) ^ (2 ^ k) =
      cmOfIndexSet F (I.image fun x ↦ (2 ^ k : ZMod N) * x) := by
  classical
  have : NeZero N := ⟨hN.pos.ne'⟩
  have h2_unit : IsUnit (2 : ZMod N) :=
    (ZMod.isUnit_iff_coprime 2 N).mpr (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun hdvd ↦ Nat.not_even_iff_odd.mpr hN (even_iff_two_dvd.mpr hdvd)))
  have hpow_inj : ∀ m : ℕ, Function.Injective (fun x : ZMod N ↦ (2 ^ m : ZMod N) * x) :=
    fun m _ _ h ↦ (h2_unit.pow m).mul_right_inj.mp h
  have hsum_J : ∀ J : Finset (ZMod N),
      cmOfIndexSet F J = Polynomial.aeval (circulantShiftMatrix N F)
        (∑ u ∈ J, (Polynomial.X : F[X]) ^ u.val) := fun J ↦ by
    ext r c
    rw [map_sum, Matrix.sum_apply, cmOfIndexSet_apply, indexVec_apply]
    have hcongr : ∑ u ∈ J,
        (Polynomial.aeval (circulantShiftMatrix N F) ((Polynomial.X : F[X]) ^ u.val)) r c =
        ∑ u ∈ J, (if (((c - r : Fin N) : ℕ) : ZMod N) = u then (1 : F) else 0) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [map_pow, Polynomial.aeval_X, circulantShiftMatrix_pow, Matrix.rowCirculant_apply,
        Pi.single_apply]
      have hiff : c - r = Fin.ofNat N u.val ↔ (((c - r : Fin N) : ℕ) : ZMod N) = u := ⟨fun h ↦ by
          rw [h]
          change ((u.val % N : ℕ) : ZMod N) = u
          rw [ZMod.natCast_mod, ZMod.natCast_zmod_val],
        fun h ↦ Fin.ext (by
          change ((c - r : Fin N) : ℕ) = u.val % N
          rw [Nat.mod_eq_of_lt u.val_lt, ← h, ZMod.val_natCast_of_lt (c - r).is_lt])⟩
      exact if_congr hiff rfl rfl
    rw [hcongr, Finset.sum_ite_eq]
  have hadd_sq : ∀ p q : F[X], (p + q) ^ 2 = p ^ 2 + q ^ 2 := fun p q ↦ by
    have h2 : (1 : F[X]) + 1 = 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add, CharP.cast_eq_zero (F[X]) 2]
    calc (p + q) ^ 2 = p ^ 2 + q ^ 2 + ((1 : F[X]) + 1) * (p * q) := by ring
      _ = p ^ 2 + q ^ 2 := by rw [h2, zero_mul, add_zero]
  have hsum_sq : ∀ (S : Finset (ZMod N)) (g : ZMod N → F[X]),
      (∑ u ∈ S, g u) ^ 2 = ∑ u ∈ S, (g u) ^ 2 := fun S g ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert u S hu ih => rw [Finset.sum_insert hu, hadd_sq, ih, Finset.sum_insert hu]
  have hsq : ∀ J : Finset (ZMod N),
      (cmOfIndexSet F J) ^ 2 = cmOfIndexSet F (J.image fun x ↦ (2 : ZMod N) * x) := fun J ↦ by
    rw [hsum_J J, hsum_J (J.image _), ← map_pow, hsum_sq, map_sum, map_sum,
      Finset.sum_image (fun x _ y _ h ↦ hpow_inj 1 (by simpa using h))]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← pow_mul, mul_comm u.val 2, map_pow, map_pow, Polynomial.aeval_X,
      circulantShiftMatrix_pow, circulantShiftMatrix_pow]
    congr 2
    apply (finEquivZMod N).injective
    change ((2 * u.val % N : ℕ) : ZMod N) = ((((2 : ZMod N) * u).val % N : ℕ) : ZMod N)
    rw [ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_zmod_val, Nat.cast_mul,
      Nat.cast_two, ZMod.natCast_zmod_val]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, hsq, Finset.image_image]
    congr 1; ext x; simp [pow_succ', mul_assoc]

end CirculantShiftAndFrobeniusPowers

end Papers.arxiv_2511_22183

end
