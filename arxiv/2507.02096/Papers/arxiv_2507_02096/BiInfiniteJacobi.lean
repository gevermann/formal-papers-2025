module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Clemens
   Thalhammer, Alexander Uhlmann, "Competing edge and bulk localisation in non-reciprocal
   disordered systems", arXiv:2507.02096 (v2), https://arxiv.org/abs/2507.02096v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02096.BlockDisordered
public import PaperLib.Analysis.Spectral.JacobiOperator.Basic

/-!
# Bi-Infinite Symmetrised Jacobi Operators and Truncations

Bi-infinite resonator unrolling along $\chi \in \mathbb{L}_D(\mathbb{Z})$, the bounded self-adjoint
symmetrised Jacobi operator $\mathcal{V}^{1/2} \mathcal{J}^\gamma \mathcal{V}^{1/2}$ on
$\ell^2(\mathbb{Z})$, and the $K$-truncation and $M$-truncation constructions from Section 3.1
of Ammari, Barandun, Thalhammer, and Uhlmann, *Competing edge and bulk
localisation in non-reciprocal disordered systems* (`arXiv:2507.02096v2`).

## Main declarations

- `exists_biInfinite_block_index`, `locateBiInfiniteResonator`: unique decomposition of every
  integer resonator index $i \in \mathbb{Z}$ into a block index $m \in \mathbb{Z}$ and intra-block
  index $k < \mathrm{len}(B_{\chi^{(m)}})$ via `signedBlockOffset`.
- `biInfiniteEll`, `biInfiniteSpacing`, `biInfiniteSpeed`, `biInfiniteGamma`: bi-infinite material
  and gauge parameter sequences induced by $\chi \in \mathbb{L}_D(\mathbb{Z})$.
- `biInfiniteWeightedOffDiag`, `biInfiniteWeightedDiag`, `infiniteSymmWeightedJacobi`: bounded
  $\ell^\infty(\mathbb{Z})$ off-diagonal and diagonal sequences and the self-adjoint operator
  $\mathcal{V}^{1/2} \mathcal{J}^\gamma \mathcal{V}^{1/2}$ on $\ell^2(\mathbb{Z})$.
- `truncIdx`, `operatorTruncation`, `truncateBlockSeq`: the $K$-truncation $A_K \in
  \mathbb{R}^{(2K+1)\times(2K+1)}$ and $M$-truncation $\chi_M \in \mathbb{L}_D(2M+1)$.

## Source correspondence

- Bi-infinite resonator unrolling, $\mathcal{J}^\gamma$, $\mathcal{V}$,
  $\mathcal{V}^{1/2} \mathcal{J}^\gamma \mathcal{V}^{1/2}$, and truncations $A_K$, $\chi_M$:
  Section 3.1 (`main.tex:364-395`).
-/

public section

noncomputable section

open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2507_02096

/-! ### Bi-Infinite Resonator Unrolling -/

private lemma le_signedBlockOffset_of_nonneg {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) {m : ℤ} (hm : 0 ≤ m) :
    m ≤ signedBlockOffset blocks chi m := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := signedBlockOffset_add_one blocks chi (n : ℤ)
    have hpos : (1 : ℤ) ≤ ((blocks (chi (n : ℤ))).len : ℤ) :=
      Nat.one_le_cast.mpr (blocks (chi (n : ℤ))).len_pos
    have hcast : (((n + 1 : ℕ) : ℤ)) = (n : ℤ) + 1 := Nat.cast_succ n
    rw [hcast, hstep]
    linarith [ih (Nat.cast_nonneg n)]

private lemma signedBlockOffset_le_of_nonpos {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) {m : ℤ} (hm : m ≤ 0) :
    signedBlockOffset blocks chi m ≤ m := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n : ℤ) := ⟨(-m).toNat, by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := signedBlockOffset_add_one blocks chi (-(((n + 1 : ℕ) : ℤ)))
    have harg : (-(((n + 1 : ℕ) : ℤ))) + 1 = -(n : ℤ) := by push_cast; ring
    rw [harg] at hstep
    have hpos : (1 : ℤ) ≤ ((blocks (chi (-(((n + 1 : ℕ) : ℤ))))).len : ℤ) :=
      Nat.one_le_cast.mpr (blocks (chi _)).len_pos
    have hih := ih (by omega)
    push_cast at hpos hstep ⊢
    linarith

/-- Every integer resonator index $i \in \mathbb{Z}$ decomposes into a block index
$m \in \mathbb{Z}$ and intra-block index $k < \mathrm{len}(B_{\chi^{(m)}})$. -/
theorem exists_biInfinite_block_index {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (i : ℤ) :
    ∃ (m : ℤ) (k : Fin (blocks (chi m)).len),
      i = signedBlockOffset blocks chi m + (k : ℕ) := by
  let L : ℤ := -|i| - 1
  let U : ℤ := |i| + 1
  have hL_nonpos : L ≤ 0 := by
    have := abs_nonneg i
    dsimp [L]; linarith
  have hU_nonneg : 0 ≤ U := by
    have := abs_nonneg i
    dsimp [U]; linarith
  have hL_le : signedBlockOffset blocks chi L ≤ i := by
    have h1 := signedBlockOffset_le_of_nonpos blocks chi hL_nonpos
    have h2 : -|i| ≤ i := neg_abs_le i
    dsimp [L] at h1
    linarith
  have hU_gt : i < signedBlockOffset blocks chi U := by
    have h1 := le_signedBlockOffset_of_nonneg blocks chi hU_nonneg
    have h2 : i ≤ |i| := le_abs_self i
    dsimp [U] at h1
    linarith
  let S := Finset.filter (fun m : ℤ ↦ signedBlockOffset blocks chi m ≤ i) (Finset.Icc L U)
  have hS_ne : S.Nonempty := by
    refine ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩, hL_le⟩⟩
    dsimp [L, U]
    linarith [abs_nonneg i]
  generalize hm_def : S.max' hS_ne = m
  have hm_mem : m ∈ S := hm_def ▸ Finset.max'_mem S hS_ne
  have hm_Icc : L ≤ m ∧ m ≤ U := Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1
  have hm_le : signedBlockOffset blocks chi m ≤ i := (Finset.mem_filter.mp hm_mem).2
  have hm_lt_U : m < U := by
    rcases lt_or_eq_of_le hm_Icc.2 with hlt | rfl
    · exact hlt
    · exact absurd hm_le (not_le.mpr hU_gt)
  have hnext_gt : i < signedBlockOffset blocks chi (m + 1) := by
    by_contra hle
    push Not at hle
    have hmem : m + 1 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hle⟩ <;> omega
    have hmax := hm_def ▸ Finset.le_max' S (m + 1) hmem
    omega
  rw [signedBlockOffset_add_one] at hnext_gt
  let k_nat : ℕ := (i - signedBlockOffset blocks chi m).toNat
  have hk_lt : k_nat < (blocks (chi m)).len := by
    dsimp [k_nat]; omega
  refine ⟨m, ⟨k_nat, hk_lt⟩, ?_⟩
  dsimp [k_nat]; omega

/-- Locate the integer block index $m \in \mathbb{Z}$ and intra-block resonator index for site
$i \in \mathbb{Z}$. -/
def locateBiInfiniteResonator {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (i : ℤ) : Σ m : ℤ, Fin (blocks (chi m)).len :=
  ⟨(exists_biInfinite_block_index blocks chi i).choose,
   (exists_biInfinite_block_index blocks chi i).choose_spec.choose⟩

lemma locateBiInfiniteResonator_spec {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (i : ℤ) :
    i = signedBlockOffset blocks chi (locateBiInfiniteResonator blocks chi i).1 +
      ((locateBiInfiniteResonator blocks chi i).2 : ℕ) :=
  (exists_biInfinite_block_index blocks chi i).choose_spec.choose_spec

lemma locateBiInfiniteResonator_offset_add {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (m : ℤ) (k : Fin (blocks (chi m)).len) :
    locateBiInfiniteResonator blocks chi (signedBlockOffset blocks chi m + (k : ℕ)) = ⟨m, k⟩ := by
  set idx := signedBlockOffset blocks chi m + (k : ℕ)
  have hspec := locateBiInfiniteResonator_spec blocks chi idx
  set p := locateBiInfiniteResonator blocks chi idx
  have hp1 : p.1 = m := by
    rcases lt_trichotomy p.1 m with hlt | heq | hgt
    · have hle1 : p.1 + 1 ≤ m := Int.add_one_le_iff.mpr hlt
      have hmono := (signedBlockOffset_strictMono blocks chi).monotone hle1
      rw [signedBlockOffset_add_one] at hmono
      have hp2 := p.2.2
      change signedBlockOffset blocks chi m + (k : ℕ) =
        signedBlockOffset blocks chi p.1 + (p.2 : ℕ) at hspec
      omega
    · exact heq
    · have hle1 : m + 1 ≤ p.1 := Int.add_one_le_iff.mpr hgt
      have hmono := (signedBlockOffset_strictMono blocks chi).monotone hle1
      rw [signedBlockOffset_add_one] at hmono
      have hk2 := k.2
      change signedBlockOffset blocks chi m + (k : ℕ) =
        signedBlockOffset blocks chi p.1 + (p.2 : ℕ) at hspec
      omega
  rcases p with ⟨m', k'⟩
  dsimp at hp1
  subst hp1
  have hk_eq : (k' : ℕ) = (k : ℕ) := by
    change signedBlockOffset blocks chi m' + (k : ℕ) =
      signedBlockOffset blocks chi m' + (k' : ℕ) at hspec
    omega
  exact Sigma.ext rfl (heq_of_eq (Fin.ext hk_eq))

/-- Bi-infinite resonator length sequence $(\ell_i)_{i \in \mathbb{Z}}$. -/
def biInfiniteEll {D : ℕ} (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D)
    (i : ℤ) : ℝ :=
  let p := locateBiInfiniteResonator blocks chi i
  (blocks (chi p.1)).chain.ell p.2

/-- Bi-infinite resonator spacing sequence $(s_i)_{i \in \mathbb{Z}}$. -/
def biInfiniteSpacing {D : ℕ} (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D)
    (i : ℤ) : ℝ :=
  let p := locateBiInfiniteResonator blocks chi i
  (blocks (chi p.1)).chain.spacing p.2

/-- Bi-infinite wave speed sequence $(v_i)_{i \in \mathbb{Z}}$. -/
def biInfiniteSpeed {D : ℕ} (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D)
    (i : ℤ) : ℝ :=
  let p := locateBiInfiniteResonator blocks chi i
  (blocks (chi p.1)).chain.speed p.2

/-- Bi-infinite imaginary gauge potential sequence $(\gamma_i)_{i \in \mathbb{Z}}$. -/
def biInfiniteGamma {D : ℕ} (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D)
    (i : ℤ) : ℝ :=
  let p := locateBiInfiniteResonator blocks chi i
  (blocks (chi p.1)).chain.gamma p.2

lemma biInfiniteEll_def {D : ℕ} (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D)
    (i : ℤ) :
    biInfiniteEll blocks chi i =
      (blocks (chi (locateBiInfiniteResonator blocks chi i).1)).chain.ell
        (locateBiInfiniteResonator blocks chi i).2 := by rfl

lemma biInfiniteSpacing_def {D : ℕ} (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D)
    (i : ℤ) :
    biInfiniteSpacing blocks chi i =
      (blocks (chi (locateBiInfiniteResonator blocks chi i).1)).chain.spacing
        (locateBiInfiniteResonator blocks chi i).2 := by rfl

lemma biInfiniteSpeed_def {D : ℕ} (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D)
    (i : ℤ) :
    biInfiniteSpeed blocks chi i =
      (blocks (chi (locateBiInfiniteResonator blocks chi i).1)).chain.speed
        (locateBiInfiniteResonator blocks chi i).2 := by rfl

lemma biInfiniteGamma_def {D : ℕ} (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D)
    (i : ℤ) :
    biInfiniteGamma blocks chi i =
      (blocks (chi (locateBiInfiniteResonator blocks chi i).1)).chain.gamma
        (locateBiInfiniteResonator blocks chi i).2 := by rfl

@[simp] lemma biInfiniteEll_offset_add {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (m : ℤ) (k : Fin (blocks (chi m)).len) :
    biInfiniteEll blocks chi (signedBlockOffset blocks chi m + (k : ℕ)) =
      (blocks (chi m)).chain.ell k := by
  dsimp [biInfiniteEll]
  rw [locateBiInfiniteResonator_offset_add]

@[simp] lemma biInfiniteSpacing_offset_add {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (m : ℤ) (k : Fin (blocks (chi m)).len) :
    biInfiniteSpacing blocks chi (signedBlockOffset blocks chi m + (k : ℕ)) =
      (blocks (chi m)).chain.spacing k := by
  dsimp [biInfiniteSpacing]
  rw [locateBiInfiniteResonator_offset_add]

@[simp] lemma biInfiniteSpeed_offset_add {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (m : ℤ) (k : Fin (blocks (chi m)).len) :
    biInfiniteSpeed blocks chi (signedBlockOffset blocks chi m + (k : ℕ)) =
      (blocks (chi m)).chain.speed k := by
  dsimp [biInfiniteSpeed]
  rw [locateBiInfiniteResonator_offset_add]

@[simp] lemma biInfiniteGamma_offset_add {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (m : ℤ) (k : Fin (blocks (chi m)).len) :
    biInfiniteGamma blocks chi (signedBlockOffset blocks chi m + (k : ℕ)) =
      (blocks (chi m)).chain.gamma k := by
  dsimp [biInfiniteGamma]
  rw [locateBiInfiniteResonator_offset_add]

lemma biInfiniteEll_pos {D : ℕ} (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D)
    (i : ℤ) : 0 < biInfiniteEll blocks chi i :=
  (blocks (chi (locateBiInfiniteResonator blocks chi i).1)).chain.ell_pos _

lemma biInfiniteSpacing_pos {D : ℕ} (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D)
    (i : ℤ) : 0 < biInfiniteSpacing blocks chi i :=
  (blocks (chi (locateBiInfiniteResonator blocks chi i).1)).chain.spacing_pos _

lemma biInfiniteSpeed_pos {D : ℕ} (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D)
    (i : ℤ) : 0 < biInfiniteSpeed blocks chi i :=
  (blocks (chi (locateBiInfiniteResonator blocks chi i).1)).chain.speed_pos _

/-! ### Bi-Infinite Jacobi Operator $\mathcal{V}^{1/2} \mathcal{J}^\gamma \mathcal{V}^{1/2}$ -/

/-- Bi-infinite symmetrised off-diagonal coupling $\bm{s}^{(i)} > 0$ of $\mathcal{J}^\gamma$. -/
def biInfiniteSymmOffDiag {D : ℕ} (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D)
    (i : ℤ) : ℝ :=
  Real.sqrt (zeta (biInfiniteGamma blocks chi i * biInfiniteEll blocks chi i) *
    zeta (-biInfiniteGamma blocks chi (i + 1) * biInfiniteEll blocks chi (i + 1))) /
    biInfiniteSpacing blocks chi i

/-- Bi-infinite symmetrised diagonal entry $\bm{q}^{(i)} > 0$ of $\mathcal{J}^\gamma$. -/
def biInfiniteSymmDiag {D : ℕ} (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D)
    (i : ℤ) : ℝ :=
  zeta (-biInfiniteGamma blocks chi i * biInfiniteEll blocks chi i) /
      biInfiniteSpacing blocks chi (i - 1) +
    zeta (biInfiniteGamma blocks chi i * biInfiniteEll blocks chi i) /
      biInfiniteSpacing blocks chi i

lemma biInfiniteSymmOffDiag_def {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (i : ℤ) :
    biInfiniteSymmOffDiag blocks chi i =
      Real.sqrt (zeta (biInfiniteGamma blocks chi i * biInfiniteEll blocks chi i) *
        zeta (-biInfiniteGamma blocks chi (i + 1) * biInfiniteEll blocks chi (i + 1))) /
        biInfiniteSpacing blocks chi i := by rfl

lemma biInfiniteSymmDiag_def {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (i : ℤ) :
    biInfiniteSymmDiag blocks chi i =
      zeta (-biInfiniteGamma blocks chi i * biInfiniteEll blocks chi i) /
          biInfiniteSpacing blocks chi (i - 1) +
        zeta (biInfiniteGamma blocks chi i * biInfiniteEll blocks chi i) /
          biInfiniteSpacing blocks chi i := by rfl

lemma biInfiniteSymmOffDiag_pos {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (i : ℤ) : 0 < biInfiniteSymmOffDiag blocks chi i :=
  div_pos (Real.sqrt_pos.mpr (mul_pos (zeta_pos _) (zeta_pos _))) (biInfiniteSpacing_pos _ _ _)

/-- Raw off-diagonal sequence of $\mathcal{V}^{1/2} \mathcal{J}^\gamma \mathcal{V}^{1/2}$, namely
$-(v_i / \sqrt{\ell_i}) \bm{s}^{(i)} (v_{i+1} / \sqrt{\ell_{i+1}})$. -/
def biInfiniteWeightedOffDiagSeq {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (i : ℤ) : ℝ :=
  -(biInfiniteSpeed blocks chi i / Real.sqrt (biInfiniteEll blocks chi i)) *
    biInfiniteSymmOffDiag blocks chi i *
    (biInfiniteSpeed blocks chi (i + 1) / Real.sqrt (biInfiniteEll blocks chi (i + 1)))

/-- Raw diagonal sequence of $\mathcal{V}^{1/2} \mathcal{J}^\gamma \mathcal{V}^{1/2}$, namely
$(v_i^2 / \ell_i) \bm{q}^{(i)}$. -/
def biInfiniteWeightedDiagSeq {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (i : ℤ) : ℝ :=
  (biInfiniteSpeed blocks chi i ^ 2 / biInfiniteEll blocks chi i) *
    biInfiniteSymmDiag blocks chi i

lemma biInfiniteWeightedOffDiagSeq_def {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (i : ℤ) :
    biInfiniteWeightedOffDiagSeq blocks chi i =
      -(biInfiniteSpeed blocks chi i / Real.sqrt (biInfiniteEll blocks chi i)) *
        biInfiniteSymmOffDiag blocks chi i *
        (biInfiniteSpeed blocks chi (i + 1) / Real.sqrt (biInfiniteEll blocks chi (i + 1))) := by
  rfl

lemma biInfiniteWeightedDiagSeq_def {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (i : ℤ) :
    biInfiniteWeightedDiagSeq blocks chi i =
      (biInfiniteSpeed blocks chi i ^ 2 / biInfiniteEll blocks chi i) *
        biInfiniteSymmDiag blocks chi i := by
  rfl

lemma biInfiniteWeightedOffDiagSeq_neg {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (i : ℤ) :
    biInfiniteWeightedOffDiagSeq blocks chi i < 0 := by
  rw [biInfiniteWeightedOffDiagSeq]
  have h1 : 0 < biInfiniteSpeed blocks chi i / Real.sqrt (biInfiniteEll blocks chi i) :=
    div_pos (biInfiniteSpeed_pos _ _ _) (Real.sqrt_pos.mpr (biInfiniteEll_pos _ _ _))
  have h2 : 0 < biInfiniteSpeed blocks chi (i + 1) / Real.sqrt (biInfiniteEll blocks chi (i + 1)) :=
    div_pos (biInfiniteSpeed_pos _ _ _) (Real.sqrt_pos.mpr (biInfiniteEll_pos _ _ _))
  have hs := biInfiniteSymmOffDiag_pos blocks chi i
  have hprod : 0 < (biInfiniteSpeed blocks chi i / Real.sqrt (biInfiniteEll blocks chi i)) *
      biInfiniteSymmOffDiag blocks chi i *
      (biInfiniteSpeed blocks chi (i + 1) / Real.sqrt (biInfiniteEll blocks chi (i + 1))) :=
    mul_pos (mul_pos h1 hs) h2
  linarith

private def siteTag {D : ℕ} (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D)
    (i : ℤ) : Σ d : Fin D, Fin (blocks d).len :=
  let p := locateBiInfiniteResonator blocks chi i
  ⟨chi p.1, p.2⟩

private lemma memℓp_biInfiniteWeightedOffDiagSeq {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) :
    Memℓp (biInfiniteWeightedOffDiagSeq blocks chi) ⊤ := by
  let α := (Σ d : Fin D, Fin (blocks d).len) × (Σ d : Fin D, Fin (blocks d).len)
  let F : α → ℝ := fun q ↦
    let c1 := (blocks q.1.1).chain
    let c2 := (blocks q.2.1).chain
    ‖-(c1.speed q.1.2 / Real.sqrt (c1.ell q.1.2)) *
      (Real.sqrt (zeta (c1.gamma q.1.2 * c1.ell q.1.2) *
        zeta (-c2.gamma q.2.2 * c2.ell q.2.2)) / c1.spacing q.1.2) *
      (c2.speed q.2.2 / Real.sqrt (c2.ell q.2.2))‖
  refine memℓp_infty ((Set.finite_range F).bddAbove.mono ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨(siteTag blocks chi i, siteTag blocks chi (i + 1)), rfl⟩

private lemma memℓp_biInfiniteWeightedDiagSeq {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) :
    Memℓp (biInfiniteWeightedDiagSeq blocks chi) ⊤ := by
  let α := (Σ d : Fin D, Fin (blocks d).len) × (Σ d : Fin D, Fin (blocks d).len)
  let F : α → ℝ := fun q ↦
    let cprev := (blocks q.1.1).chain
    let ccur := (blocks q.2.1).chain
    ‖(ccur.speed q.2.2 ^ 2 / ccur.ell q.2.2) *
      (zeta (-ccur.gamma q.2.2 * ccur.ell q.2.2) / cprev.spacing q.1.2 +
        zeta (ccur.gamma q.2.2 * ccur.ell q.2.2) / ccur.spacing q.2.2)‖
  refine memℓp_infty ((Set.finite_range F).bddAbove.mono ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨(siteTag blocks chi (i - 1), siteTag blocks chi i), rfl⟩

/-- Bundled $\ell^\infty(\mathbb{Z})$ off-diagonal sequence of
$\mathcal{V}^{1/2} \mathcal{J}^\gamma \mathcal{V}^{1/2}$. -/
def biInfiniteWeightedOffDiag {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) : lp (fun _ : ℤ ↦ ℝ) ⊤ :=
  ⟨biInfiniteWeightedOffDiagSeq blocks chi, memℓp_biInfiniteWeightedOffDiagSeq blocks chi⟩

/-- Bundled $\ell^\infty(\mathbb{Z})$ diagonal sequence of
$\mathcal{V}^{1/2} \mathcal{J}^\gamma \mathcal{V}^{1/2}$. -/
def biInfiniteWeightedDiag {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) : lp (fun _ : ℤ ↦ ℝ) ⊤ :=
  ⟨biInfiniteWeightedDiagSeq blocks chi, memℓp_biInfiniteWeightedDiagSeq blocks chi⟩

@[simp] lemma biInfiniteWeightedOffDiag_apply {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (i : ℤ) :
    biInfiniteWeightedOffDiag blocks chi i = biInfiniteWeightedOffDiagSeq blocks chi i := by rfl

@[simp] lemma biInfiniteWeightedDiag_apply {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (i : ℤ) :
    biInfiniteWeightedDiag blocks chi i = biInfiniteWeightedDiagSeq blocks chi i := by rfl

/-- The bounded self-adjoint symmetrised Jacobi operator
$\mathcal{V}^{1/2} \mathcal{J}^\gamma \mathcal{V}^{1/2}$ on $\ell^2(\mathbb{Z})$. -/
def infiniteSymmWeightedJacobi {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  JacobiOperator.jacobiOperator
    (biInfiniteWeightedOffDiag blocks chi) (biInfiniteWeightedDiag blocks chi)

lemma infiniteSymmWeightedJacobi_def {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) :
    infiniteSymmWeightedJacobi blocks chi =
      JacobiOperator.jacobiOperator
        (biInfiniteWeightedOffDiag blocks chi) (biInfiniteWeightedDiag blocks chi) := by rfl

@[simp] lemma infiniteSymmWeightedJacobi_apply {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    infiniteSymmWeightedJacobi blocks chi ψ n =
      (biInfiniteWeightedOffDiagSeq blocks chi n : ℂ) * ψ (n + 1) +
        (biInfiniteWeightedDiagSeq blocks chi n : ℂ) * ψ n +
        (biInfiniteWeightedOffDiagSeq blocks chi (n - 1) : ℂ) * ψ (n - 1) := by
  simp [infiniteSymmWeightedJacobi]

/-- Self-adjointness of $\mathcal{V}^{1/2} \mathcal{J}^\gamma \mathcal{V}^{1/2}$ on
$\ell^2(\mathbb{Z})$. -/
theorem isSelfAdjoint_infiniteSymmWeightedJacobi {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) :
    IsSelfAdjoint (infiniteSymmWeightedJacobi blocks chi) :=
  JacobiOperator.isSelfAdjoint_jacobiOperator _ _

/-- Equality of complex and cast real spectra of
$\mathcal{V}^{1/2} \mathcal{J}^\gamma \mathcal{V}^{1/2}$. -/
theorem spectrum_complex_infiniteSymmWeightedJacobi {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) :
    spectrum ℂ (infiniteSymmWeightedJacobi blocks chi) =
      ((↑) : ℝ → ℂ) '' spectrum ℝ (infiniteSymmWeightedJacobi blocks chi) :=
  JacobiOperator.spectrum_complex_jacobiOperator_eq_image_real _ _

/-! ### $K$-Truncations and $M$-Truncations -/

/-- Order-preserving index map `r ↦ (r : ℤ) - (K : ℤ)` identifying `Fin (2 * K + 1)` with
`{-K, ..., K}`. -/
@[expose] def truncIdx (K : ℕ) (r : Fin (2 * K + 1)) : ℤ :=
  (r : ℤ) - (K : ℤ)

@[simp] lemma truncIdx_abs_le (K : ℕ) (r : Fin (2 * K + 1)) :
    |truncIdx K r| ≤ (K : ℤ) := by
  have hr := r.2
  rw [abs_le]
  dsimp [truncIdx]
  omega

lemma truncIdx_injective (K : ℕ) : Function.Injective (truncIdx K) := by
  intro r s h
  dsimp [truncIdx] at h
  exact Fin.ext (by omega)

/-- The $K$-truncation $A_K \in \mathbb{R}^{(2K+1)\times(2K+1)}$ of a bounded operator
$A : \ell^2(\mathbb{Z}) \to \ell^2(\mathbb{Z})$, defined by $(A_K)_{i,j} = \mathrm{Re}\,A_{i,j}$
for $|i|, |j| \le K$. -/
def operatorTruncation (A : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) (K : ℕ) :
    Matrix (Fin (2 * K + 1)) (Fin (2 * K + 1)) ℝ :=
  Matrix.of fun r s ↦ (A (lp.single 2 (truncIdx K s) 1) (truncIdx K r)).re

lemma operatorTruncation_apply (A : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) (K : ℕ)
    (r s : Fin (2 * K + 1)) :
    operatorTruncation A K r s = (A (lp.single 2 (truncIdx K s) 1) (truncIdx K r)).re := by rfl

/-- Explicit tridiagonal matrix entries of the $K$-truncation of `JacobiOperator.jacobiOperator`. -/
lemma operatorTruncation_jacobiOperator (a b : lp (fun _ : ℤ ↦ ℝ) ⊤) (K : ℕ)
    (r s : Fin (2 * K + 1)) :
    operatorTruncation (JacobiOperator.jacobiOperator a b) K r s =
      if r = s then b (truncIdx K r)
      else if (s : ℕ) = (r : ℕ) + 1 then a (truncIdx K r)
      else if (r : ℕ) = (s : ℕ) + 1 then a (truncIdx K s)
      else 0 := by
  rw [operatorTruncation_apply, JacobiOperator.jacobiOperator_apply]
  simp only [lp.single_apply, Pi.single_apply]
  by_cases hrs : r = s
  · subst hrs
    have h1 : truncIdx K r + 1 ≠ truncIdx K r := by omega
    have h2 : truncIdx K r - 1 ≠ truncIdx K r := by omega
    simp [h1, h2]
  · simp only [hrs, ↓reduceIte]
    by_cases hsup : (s : ℕ) = (r : ℕ) + 1
    · have h1 : truncIdx K r + 1 = truncIdx K s := by dsimp [truncIdx]; omega
      have h2 : truncIdx K r ≠ truncIdx K s := by dsimp [truncIdx]; omega
      have h3 : truncIdx K r - 1 ≠ truncIdx K s := by dsimp [truncIdx]; omega
      simp [hsup, h1, h2, h3]
    · simp only [hsup, ↓reduceIte]
      by_cases hsub : (r : ℕ) = (s : ℕ) + 1
      · have h1 : truncIdx K r + 1 ≠ truncIdx K s := by dsimp [truncIdx]; omega
        have h2 : truncIdx K r ≠ truncIdx K s := by dsimp [truncIdx]; omega
        have h3 : truncIdx K r - 1 = truncIdx K s := by dsimp [truncIdx]; omega
        simp [hsub, h1, h2, h3]
      · have h1 : truncIdx K r + 1 ≠ truncIdx K s := by
          dsimp [truncIdx]; intro heq; apply hsup; omega
        have h2 : truncIdx K r ≠ truncIdx K s := fun heq ↦ hrs (truncIdx_injective K heq)
        have h3 : truncIdx K r - 1 ≠ truncIdx K s := by
          dsimp [truncIdx]; intro heq; apply hsub; omega
        simp [hsub, h1, h2, h3]

/-- Symmetry of the $K$-truncation of any whole-line Jacobi operator. -/
theorem isSymm_operatorTruncation_jacobiOperator (a b : lp (fun _ : ℤ ↦ ℝ) ⊤) (K : ℕ) :
    (operatorTruncation (JacobiOperator.jacobiOperator a b) K).IsSymm := by
  ext r s
  rw [Matrix.transpose_apply, operatorTruncation_jacobiOperator, operatorTruncation_jacobiOperator]
  by_cases hrs : r = s
  · subst hrs; simp
  · have hsr : s ≠ r := Ne.symm hrs
    simp only [hrs, hsr, ↓reduceIte]
    by_cases h1 : (r : ℕ) = (s : ℕ) + 1
    · have h2 : (s : ℕ) ≠ (r : ℕ) + 1 := by omega
      simp only [h2, ↓reduceIte]
    · simp only [h1, ↓reduceIte]

/-- Hermitian property of the $K$-truncation of
$\mathcal{V}^{1/2} \mathcal{J}^\gamma \mathcal{V}^{1/2}$. -/
theorem isHermitian_operatorTruncation_infiniteSymmWeightedJacobi {D : ℕ}
    (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D) (K : ℕ) :
    (operatorTruncation (infiniteSymmWeightedJacobi blocks chi) K).IsHermitian :=
  isSymm_operatorTruncation_jacobiOperator _ _ K

/-- The $M$-truncation $\chi_M \in \mathbb{L}_D(2M+1)$ of a bi-infinite block sequence
$\chi \in \mathbb{L}_D(\mathbb{Z})$, satisfying $\chi_M^{(i)} = \chi^{(i)}$ for $|i| \le M$. -/
def truncateBlockSeq {D : ℕ} (M : ℕ) (chi : BiInfiniteBlockSeq D) :
    FiniteBlockSeq D (2 * M + 1) :=
  fun j ↦ chi (truncIdx M j)

@[simp] lemma truncateBlockSeq_apply {D : ℕ} (M : ℕ) (chi : BiInfiniteBlockSeq D)
    (j : Fin (2 * M + 1)) :
    truncateBlockSeq M chi j = chi (truncIdx M j) := by rfl

end Papers.arxiv_2507_02096
