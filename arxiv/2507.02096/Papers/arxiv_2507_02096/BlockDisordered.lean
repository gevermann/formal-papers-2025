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

public import Papers.arxiv_2507_02096.Setting

/-!
# Nonreciprocal Block Disordered Resonator Systems

Formalization of Section 2.3 of Ammari, Barandun, Thalhammer, and Uhlmann, *Competing edge and
bulk localisation in non-reciprocal disordered systems* (`arXiv:2507.02096v2`).

## Main declarations

- `ResonatorBlock`, `FiniteBlockSeq`, `BiInfiniteBlockSeq`: constituent multi-resonator building
  blocks $B_d$ and finite/bi-infinite block sequences $\chi \in \mathbb{L}_D(M)$ and
  $\chi \in \mathbb{L}_D(\mathbb{Z})$.
- `totalResonators`, `blockOffset`, `le_totalResonators`, `locateBlockResonator`,
  `unrollFiniteBlocks`, `signedBlockOffset`: block offset indexing, global resonator count
  $M \le N$, finite chain unrolling, and bi-infinite signed resonator offsets.
- `standardMonomerBlock`, `standardDimerBlock`, `standardBlocks`, `standardBlocks_phase_eq`,
  `fig1BlockSeq`, `totalResonators_fig1BlockSeq`, `example24BlockSeq`,
  `totalResonators_example24BlockSeq`: the standard monomer and dimer blocks of
  `\label{ex:standard_blocks}`, equal total nonreciprocal phase $2\gamma$, and the concrete
  realisations in `\label{fig:disorderedsketch}` and `\label{ex:standard_blocks}`.

## Source correspondence

- `\label{fig:disorderedsketch}`, `\label{ex:standard_blocks}`: Section 2.3.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2507_02096

/-- A resonator building block $B_d$ consisting of $\mathrm{len}(B_d) \ge 1$ resonators. -/
@[ext] structure ResonatorBlock where
  /-- Number of constituent resonators $\mathrm{len}(B_d) \ge 1$. -/
  len : ℕ
  /-- Every block contains at least one resonator. -/
  len_pos : 0 < len
  /-- Internal resonator chain of the block. -/
  chain : ResonatorChain len

/-- Finite block index sequence $\chi \in \mathbb{L}_D(M) = \{0, \dots, D-1\}^M$. -/
abbrev FiniteBlockSeq (D M : ℕ) : Type := Fin M → Fin D

/-- Bi-infinite block index sequence $\chi \in \mathbb{L}_D(\mathbb{Z}) =
\{0, \dots, D-1\}^{\mathbb{Z}}$. -/
abbrev BiInfiniteBlockSeq (D : ℕ) : Type := ℤ → Fin D

/-- Total number of resonators $N = \sum_{j=1}^M \mathrm{len}(B_{\chi^{(j)}})$ in a finite block
configuration. -/
@[expose] def totalResonators {D M : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : FiniteBlockSeq D M) : ℕ :=
  ∑ j : Fin M, (blocks (chi j)).len

lemma totalResonators_def {D M : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : FiniteBlockSeq D M) :
    totalResonators blocks chi = ∑ j : Fin M, (blocks (chi j)).len := by rfl

/-- Block offset $O_j = \sum_{r < j} \mathrm{len}(B_{\chi^{(r)}})$ giving the starting resonator
index of the $j$-th block. -/
def blockOffset {D M : ℕ} (blocks : Fin D → ResonatorBlock) (chi : FiniteBlockSeq D M)
    (j : Fin M) : ℕ :=
  ∑ r ∈ Finset.filter (· < j) Finset.univ, (blocks (chi r)).len

lemma blockOffset_def {D M : ℕ} (blocks : Fin D → ResonatorBlock) (chi : FiniteBlockSeq D M)
    (j : Fin M) :
    blockOffset blocks chi j =
      ∑ r ∈ Finset.filter (· < j) Finset.univ, (blocks (chi r)).len := by rfl

lemma blockOffset_zero {D M : ℕ} (blocks : Fin D → ResonatorBlock) (chi : FiniteBlockSeq D M)
    (hM : 0 < M) : blockOffset blocks chi ⟨0, hM⟩ = 0 := by
  have hempty : Finset.filter (· < (⟨0, hM⟩ : Fin M)) Finset.univ = ∅ := by
    ext r; simp [Fin.lt_def]
  simp [blockOffset, hempty]

lemma blockOffset_succ {D M : ℕ} (blocks : Fin D → ResonatorBlock) (chi : FiniteBlockSeq D M)
    (j : ℕ) (hj : j + 1 < M) :
    blockOffset blocks chi ⟨j + 1, hj⟩ =
      blockOffset blocks chi ⟨j, Nat.lt_of_succ_lt hj⟩ +
        (blocks (chi ⟨j, Nat.lt_of_succ_lt hj⟩)).len := by
  have hsplit : Finset.filter (· < (⟨j + 1, hj⟩ : Fin M)) Finset.univ =
      insert ⟨j, Nat.lt_of_succ_lt hj⟩
        (Finset.filter (· < (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin M)) Finset.univ) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff]
    omega
  rw [blockOffset, hsplit, Finset.sum_insert (by simp [Fin.lt_def]), add_comm, blockOffset]

lemma blockOffset_add_len_le {D M : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : FiniteBlockSeq D M) {j₁ j₂ : Fin M} (hlt : j₁ < j₂) :
    blockOffset blocks chi j₁ + (blocks (chi j₁)).len ≤ blockOffset blocks chi j₂ := by
  have hsub : insert j₁ (Finset.filter (· < j₁) Finset.univ) ⊆
      Finset.filter (· < j₂) Finset.univ := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rcases hr with rfl | hr
    · exact hlt
    · exact lt_trans hr hlt
  calc blockOffset blocks chi j₁ + (blocks (chi j₁)).len
      = ∑ r ∈ insert j₁ (Finset.filter (· < j₁) Finset.univ), (blocks (chi r)).len := by
        rw [Finset.sum_insert (by simp), add_comm, blockOffset]
    _ ≤ ∑ r ∈ Finset.filter (· < j₂) Finset.univ, (blocks (chi r)).len :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
    _ = blockOffset blocks chi j₂ := rfl

lemma blockOffset_add_len_le_totalResonators {D M : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : FiniteBlockSeq D M) (j : Fin M) :
    blockOffset blocks chi j + (blocks (chi j)).len ≤ totalResonators blocks chi := by
  have hsub : insert j (Finset.filter (· < j) Finset.univ) ⊆ Finset.univ := Finset.subset_univ _
  calc blockOffset blocks chi j + (blocks (chi j)).len
      = ∑ r ∈ insert j (Finset.filter (· < j) Finset.univ), (blocks (chi r)).len := by
        rw [Finset.sum_insert (by simp), add_comm, blockOffset]
    _ ≤ ∑ r ∈ Finset.univ, (blocks (chi r)).len :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
    _ = totalResonators blocks chi := rfl

/-- Every finite block sequence satisfies $M \le N$. -/
theorem le_totalResonators {D M : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : FiniteBlockSeq D M) : M ≤ totalResonators blocks chi := by
  calc M = ∑ _j : Fin M, 1 := by simp
    _ ≤ ∑ j : Fin M, (blocks (chi j)).len :=
        Finset.sum_le_sum fun j _ ↦ (blocks (chi j)).len_pos

/-- Decomposition of any global resonator index `i < totalResonators blocks chi` into a block
index `j : Fin M` and intra-block offset `k : Fin (blocks (chi j)).len`. -/
theorem exists_block_index {D M : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : FiniteBlockSeq D M) (i : Fin (totalResonators blocks chi)) :
    ∃ (j : Fin M) (k : Fin (blocks (chi j)).len),
      (i : ℕ) = blockOffset blocks chi j + (k : ℕ) := by
  have hi_lt : (i : ℕ) < totalResonators blocks chi := i.2
  have hM_pos : 0 < M := by
    by_contra hM0
    push Not at hM0
    have hM_eq : M = 0 := Nat.eq_zero_of_le_zero hM0
    subst hM_eq
    simp [totalResonators] at hi_lt
  let S := Finset.filter (fun j : Fin M ↦ blockOffset blocks chi j ≤ (i : ℕ)) Finset.univ
  have hS_ne : S.Nonempty := by
    refine ⟨⟨0, hM_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [blockOffset_zero]
    exact Nat.zero_le _
  generalize hj_def : S.max' hS_ne = j
  have hj_mem : j ∈ S := hj_def ▸ Finset.max'_mem S hS_ne
  have hj_le : blockOffset blocks chi j ≤ (i : ℕ) := (Finset.mem_filter.mp hj_mem).2
  have hlt_next : (i : ℕ) < blockOffset blocks chi j + (blocks (chi j)).len := by
    by_cases hlast : (j : ℕ) + 1 < M
    · let j' : Fin M := ⟨(j : ℕ) + 1, hlast⟩
      have hj'_not : j' ∉ S := fun hmem ↦ by
        have hle : j' ≤ j := hj_def ▸ Finset.le_max' S j' hmem
        simp [Fin.le_def, j'] at hle
      have hgt : (i : ℕ) < blockOffset blocks chi j' := by
        by_contra hle'
        push Not at hle'
        exact hj'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j', hle'⟩)
      have hoff : blockOffset blocks chi j' =
          blockOffset blocks chi j + (blocks (chi j)).len := blockOffset_succ blocks chi j hlast
      rwa [hoff] at hgt
    · have hj_lt := j.2
      have hj_val : (j : ℕ) = M - 1 := by omega
      have hj_eq : j = ⟨M - 1, Nat.sub_lt hM_pos zero_lt_one⟩ := Fin.ext hj_val
      subst hj_eq
      have htot : totalResonators blocks chi =
          blockOffset blocks chi ⟨M - 1, Nat.sub_lt hM_pos zero_lt_one⟩ +
            (blocks (chi ⟨M - 1, Nat.sub_lt hM_pos zero_lt_one⟩)).len := by
        have huniv : (Finset.univ : Finset (Fin M)) =
            insert ⟨M - 1, Nat.sub_lt hM_pos zero_lt_one⟩
              (Finset.filter
                (· < (⟨M - 1, Nat.sub_lt hM_pos zero_lt_one⟩ : Fin M)) Finset.univ) := by
          ext r
          have hr_lt : (r : ℕ) < M := r.2
          simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_filter, true_and,
            Fin.ext_iff, Fin.lt_def]
          omega
        rw [totalResonators_def, huniv, Finset.sum_insert (by simp), add_comm, blockOffset]
      omega
  exact ⟨j, ⟨(i : ℕ) - blockOffset blocks chi j, by omega⟩, by dsimp; omega⟩

/-- Locate the block index and intra-block resonator index for resonator `i` in an unrolled finite
block sequence. -/
def locateBlockResonator {D M : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : FiniteBlockSeq D M) (i : Fin (totalResonators blocks chi)) :
    Σ j : Fin M, Fin (blocks (chi j)).len :=
  ⟨(exists_block_index blocks chi i).choose,
   (exists_block_index blocks chi i).choose_spec.choose⟩

lemma locateBlockResonator_spec {D M : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : FiniteBlockSeq D M) (i : Fin (totalResonators blocks chi)) :
    (i : ℕ) = blockOffset blocks chi (locateBlockResonator blocks chi i).1 +
      ((locateBlockResonator blocks chi i).2 : ℕ) :=
  (exists_block_index blocks chi i).choose_spec.choose_spec

lemma locateBlockResonator_offset_add {D M : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : FiniteBlockSeq D M) (j : Fin M) (k : Fin (blocks (chi j)).len) :
    locateBlockResonator blocks chi
      ⟨blockOffset blocks chi j + (k : ℕ),
        lt_of_lt_of_le (Nat.add_lt_add_left k.2 _)
          (blockOffset_add_len_le_totalResonators blocks chi j)⟩ = ⟨j, k⟩ := by
  set idx : Fin (totalResonators blocks chi) :=
    ⟨blockOffset blocks chi j + (k : ℕ),
      lt_of_lt_of_le (Nat.add_lt_add_left k.2 _)
        (blockOffset_add_len_le_totalResonators blocks chi j)⟩
  have hspec := locateBlockResonator_spec blocks chi idx
  set p := locateBlockResonator blocks chi idx
  have hp1 : p.1 = j := by
    rcases lt_trichotomy p.1 j with hlt | heq | hgt
    · have hle := blockOffset_add_len_le blocks chi hlt
      have hp2 := p.2.2
      change blockOffset blocks chi j + (k : ℕ) = blockOffset blocks chi p.1 + (p.2 : ℕ) at hspec
      omega
    · exact heq
    · have hle := blockOffset_add_len_le blocks chi hgt
      have hk2 := k.2
      change blockOffset blocks chi j + (k : ℕ) = blockOffset blocks chi p.1 + (p.2 : ℕ) at hspec
      omega
  rcases p with ⟨j', k'⟩
  dsimp at hp1
  subst hp1
  have hk_eq : (k' : ℕ) = (k : ℕ) := by
    change blockOffset blocks chi j' + (k : ℕ) = blockOffset blocks chi j' + (k' : ℕ) at hspec
    omega
  exact Sigma.ext rfl (heq_of_eq (Fin.ext hk_eq))

/-- Unroll a finite block sequence $\chi \in \mathbb{L}_D(M)$ into a `ResonatorChain` of length
$N = \mathrm{totalResonators}(\mathrm{blocks}, \chi)$. -/
def unrollFiniteBlocks {D M : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : FiniteBlockSeq D M) : ResonatorChain (totalResonators blocks chi) where
  ell i := let p := locateBlockResonator blocks chi i; (blocks (chi p.1)).chain.ell p.2
  spacing i := let p := locateBlockResonator blocks chi i; (blocks (chi p.1)).chain.spacing p.2
  speed i := let p := locateBlockResonator blocks chi i; (blocks (chi p.1)).chain.speed p.2
  gamma i := let p := locateBlockResonator blocks chi i; (blocks (chi p.1)).chain.gamma p.2
  ell_pos i := (blocks (chi (locateBlockResonator blocks chi i).1)).chain.ell_pos _
  spacing_pos i := (blocks (chi (locateBlockResonator blocks chi i).1)).chain.spacing_pos _
  speed_pos i := (blocks (chi (locateBlockResonator blocks chi i).1)).chain.speed_pos _

@[simp] lemma unrollFiniteBlocks_ell {D M : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : FiniteBlockSeq D M) (i : Fin (totalResonators blocks chi)) :
    (unrollFiniteBlocks blocks chi).ell i =
      (blocks (chi (locateBlockResonator blocks chi i).1)).chain.ell
        (locateBlockResonator blocks chi i).2 := by rfl

@[simp] lemma unrollFiniteBlocks_spacing {D M : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : FiniteBlockSeq D M) (i : Fin (totalResonators blocks chi)) :
    (unrollFiniteBlocks blocks chi).spacing i =
      (blocks (chi (locateBlockResonator blocks chi i).1)).chain.spacing
        (locateBlockResonator blocks chi i).2 := by rfl

@[simp] lemma unrollFiniteBlocks_speed {D M : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : FiniteBlockSeq D M) (i : Fin (totalResonators blocks chi)) :
    (unrollFiniteBlocks blocks chi).speed i =
      (blocks (chi (locateBlockResonator blocks chi i).1)).chain.speed
        (locateBlockResonator blocks chi i).2 := by rfl

@[simp] lemma unrollFiniteBlocks_gamma {D M : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : FiniteBlockSeq D M) (i : Fin (totalResonators blocks chi)) :
    (unrollFiniteBlocks blocks chi).gamma i =
      (blocks (chi (locateBlockResonator blocks chi i).1)).chain.gamma
        (locateBlockResonator blocks chi i).2 := by rfl

/-- Signed resonator count before block $m \in \mathbb{Z}$ along a bi-infinite block sequence
$\chi \in \mathbb{L}_D(\mathbb{Z})$, normalized so block $0$ starts at resonator $0$. -/
def signedBlockOffset {D : ℕ} (blocks : Fin D → ResonatorBlock) (chi : BiInfiniteBlockSeq D) :
    ℤ → ℤ
  | Int.ofNat m => ∑ r ∈ Finset.range m, ((blocks (chi (r : ℤ))).len : ℤ)
  | Int.negSucc m => -∑ r ∈ Finset.range (m + 1), ((blocks (chi (-((r + 1 : ℕ) : ℤ)))).len : ℤ)

@[simp] lemma signedBlockOffset_zero {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) : signedBlockOffset blocks chi 0 = 0 := by rfl

lemma signedBlockOffset_natCast {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (m : ℕ) :
    signedBlockOffset blocks chi (m : ℤ) =
      ∑ r ∈ Finset.range m, ((blocks (chi (r : ℤ))).len : ℤ) := by rfl

/-- Step identity `signedBlockOffset (m + 1) = signedBlockOffset m + len(B_{\chi(m)})`. -/
lemma signedBlockOffset_add_one {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) (m : ℤ) :
    signedBlockOffset blocks chi (m + 1) =
      signedBlockOffset blocks chi m + ((blocks (chi m)).len : ℤ) := by
  cases m with
  | ofNat k =>
    change (∑ r ∈ Finset.range (k + 1), ((blocks (chi (r : ℤ))).len : ℤ)) =
      (∑ r ∈ Finset.range k, ((blocks (chi (r : ℤ))).len : ℤ)) +
        ((blocks (chi (k : ℤ))).len : ℤ)
    rw [Finset.sum_range_succ]
  | negSucc k =>
    cases k with
    | zero =>
      change (0 : ℤ) = -((blocks (chi (-1))).len : ℤ) + ((blocks (chi (-1))).len : ℤ)
      ring
    | succ r =>
      change -(∑ s ∈ Finset.range (r + 1), ((blocks (chi (-((s + 1 : ℕ) : ℤ)))).len : ℤ)) =
        -(∑ s ∈ Finset.range (r + 2), ((blocks (chi (-((s + 1 : ℕ) : ℤ)))).len : ℤ)) +
          ((blocks (chi (Int.negSucc (r + 1)))).len : ℤ)
      have hidx : (-(((r + 1) + 1 : ℕ) : ℤ)) = Int.negSucc (r + 1) := rfl
      simp only [Finset.sum_range_succ, hidx]
      ring

/-- Strict monotonicity of `signedBlockOffset` across integer block indices. -/
lemma signedBlockOffset_strictMono {D : ℕ} (blocks : Fin D → ResonatorBlock)
    (chi : BiInfiniteBlockSeq D) : StrictMono (signedBlockOffset blocks chi) := by
  refine strictMono_int_of_lt_succ fun m ↦ ?_
  rw [signedBlockOffset_add_one]
  have hpos : (0 : ℤ) < ((blocks (chi m)).len : ℤ) :=
    Nat.cast_pos.mpr (blocks (chi m)).len_pos
  linarith

/-- The standard monomer block $B_{\mathrm{monomer}}$: $\mathrm{len} = 1$, $\ell_1 = 2$,
$s_1 = 2$, $v_1 = 1$, $\gamma_1 = \gamma$. -/
@[expose] def standardMonomerBlock (gamma : ℝ) : ResonatorBlock where
  len := 1
  len_pos := zero_lt_one
  chain :=
    { ell := fun _ ↦ 2
      spacing := fun _ ↦ 2
      speed := fun _ ↦ 1
      gamma := fun _ ↦ gamma
      ell_pos := fun _ ↦ by norm_num
      spacing_pos := fun _ ↦ by norm_num
      speed_pos := fun _ ↦ by norm_num }

@[simp] lemma standardMonomerBlock_len (gamma : ℝ) :
    (standardMonomerBlock gamma).len = 1 := by rfl
@[simp] lemma standardMonomerBlock_ell (gamma : ℝ) (i : Fin (standardMonomerBlock gamma).len) :
    (standardMonomerBlock gamma).chain.ell i = 2 := by rfl
@[simp] lemma standardMonomerBlock_spacing (gamma : ℝ)
    (i : Fin (standardMonomerBlock gamma).len) :
    (standardMonomerBlock gamma).chain.spacing i = 2 := by rfl
@[simp] lemma standardMonomerBlock_speed (gamma : ℝ)
    (i : Fin (standardMonomerBlock gamma).len) :
    (standardMonomerBlock gamma).chain.speed i = 1 := by rfl
@[simp] lemma standardMonomerBlock_gamma (gamma : ℝ)
    (i : Fin (standardMonomerBlock gamma).len) :
    (standardMonomerBlock gamma).chain.gamma i = gamma := by rfl

/-- The standard dimer block $B_{\mathrm{dimer}}$: $\mathrm{len} = 2$, $\ell_1 = \ell_2 = 1$,
$s_1 = 1$, $s_2 = 2$, $v_1 = v_2 = 1$, $\gamma_1 = \gamma_2 = \gamma$. -/
@[expose] def standardDimerBlock (gamma : ℝ) : ResonatorBlock where
  len := 2
  len_pos := by norm_num
  chain :=
    { ell := fun _ ↦ 1
      spacing := ![1, 2]
      speed := fun _ ↦ 1
      gamma := fun _ ↦ gamma
      ell_pos := fun _ ↦ by norm_num
      spacing_pos := fun i ↦ by fin_cases i <;> norm_num
      speed_pos := fun _ ↦ by norm_num }

@[simp] lemma standardDimerBlock_len (gamma : ℝ) :
    (standardDimerBlock gamma).len = 2 := by rfl
@[simp] lemma standardDimerBlock_ell (gamma : ℝ) (i : Fin (standardDimerBlock gamma).len) :
    (standardDimerBlock gamma).chain.ell i = 1 := by rfl
@[simp] lemma standardDimerBlock_spacing_zero (gamma : ℝ) :
    (standardDimerBlock gamma).chain.spacing ⟨0, by simp⟩ = 1 := by rfl
@[simp] lemma standardDimerBlock_spacing_one (gamma : ℝ) :
    (standardDimerBlock gamma).chain.spacing ⟨1, by simp⟩ = 2 := by rfl
@[simp] lemma standardDimerBlock_speed (gamma : ℝ) (i : Fin (standardDimerBlock gamma).len) :
    (standardDimerBlock gamma).chain.speed i = 1 := by rfl
@[simp] lemma standardDimerBlock_gamma (gamma : ℝ) (i : Fin (standardDimerBlock gamma).len) :
    (standardDimerBlock gamma).chain.gamma i = gamma := by rfl

/-- The two-block monomer--dimer family
$\{B_1, B_2\} = \{B_{\mathrm{monomer}}, B_{\mathrm{dimer}}\}$. -/
@[expose] def standardBlocks (gamma : ℝ) : Fin 2 → ResonatorBlock :=
  ![standardMonomerBlock gamma, standardDimerBlock gamma]

@[simp] lemma standardBlocks_zero (gamma : ℝ) :
    standardBlocks gamma 0 = standardMonomerBlock gamma := by rfl

@[simp] lemma standardBlocks_one (gamma : ℝ) :
    standardBlocks gamma 1 = standardDimerBlock gamma := by rfl

/-- Equal total nonreciprocal phase
$\sum_{k=1}^{\mathrm{len}(B_d)} \gamma_k(B_d)\ell_k(B_d) = 2\gamma$ across the monomer and dimer
blocks. -/
theorem standardBlocks_phase_eq (gamma : ℝ) (d : Fin 2) :
    ∑ k : Fin (standardBlocks gamma d).len,
      (standardBlocks gamma d).chain.gamma k *
        (standardBlocks gamma d).chain.ell k = 2 * gamma := by
  fin_cases d
  · change ∑ _k : Fin 1, gamma * 2 = 2 * gamma
    simp [mul_comm]
  · change ∑ _k : Fin 2, gamma * 1 = 2 * gamma
    simp

/-- The $M = 3$ monomer--dimer--monomer block sequence $\chi = (1, 2, 1)$ (zero-indexed
`![0, 1, 0]`). -/
def fig1BlockSeq : FiniteBlockSeq 2 3 := ![0, 1, 0]

/-- Total resonator count $N = 4$ for $\chi = (1, 2, 1)$. -/
theorem totalResonators_fig1BlockSeq (gamma : ℝ) :
    totalResonators (standardBlocks gamma) fig1BlockSeq = 4 := by
  simp [totalResonators, Fin.sum_univ_three, fig1BlockSeq]

/-- The $M = 14$ monomer--dimer block sequence $\chi = (1,1,1,1,2,1,1,1,1,1,2,1,1,1)$. -/
def example24BlockSeq : FiniteBlockSeq 2 14 :=
  ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0]

/-- Total resonator count $N = 16$ for `example24BlockSeq`. -/
theorem totalResonators_example24BlockSeq (gamma : ℝ) :
    totalResonators (standardBlocks gamma) example24BlockSeq = 16 := by
  simp [totalResonators, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, example24BlockSeq]

end Papers.arxiv_2507_02096
