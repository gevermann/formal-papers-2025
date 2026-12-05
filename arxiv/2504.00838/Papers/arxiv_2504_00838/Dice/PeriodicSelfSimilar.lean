module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Petrogradsky, "Dice periodic
   groups", arXiv:2504.00838, https://arxiv.org/abs/2504.00838. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00838.Dice.Defs
public import Papers.arxiv_2504_00838.Tetrahedron.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases

/-!
# Periodic Self-Similar Dice Groups, Tetrahedron Realization, and Concrete Witnesses

This module formalizes $M$-periodic dice group constructions, their canonical self-similar
embedding into regular rooted tree automorphism groups via $M$-level block grouping, the
propagation of lucky dice rolls across all periods, the explicit realization of the Section 2
tetrahedron group as a constant-alphabet lucky dice group, and concrete witnesses and sharp
obstruction results for the periodicity and lucky-roll conditions.

## Main declarations

* `Papers.arxiv_2504_00838.DiceRoll.castAlphabet`, `DiceRoll.IsPeriodic`,
  `DiceRoll.eq_p_and_N_of_mulEquiv`: $M$-periodicity of cubes and defining points, together with
  uniqueness of $(p_i, N_i)$ from cube group isomorphism.
* `DiceRoll.periodicPrimeSet`, `DiceRoll.isLuckyD_add_period`,
  `DiceRoll.exists_ge_isLuckyD_of_periodic`: finite prime support, shift invariance of lucky dice
  rolls, and propagation of a single lucky roll in the period to infinitely many levels.
* `DiceRoll.shift_directedAut`, `DiceRoll.map_shift_groupAt`,
  `DiceRoll.periodicDiceGroupEquiv`, `DiceRoll.isSelfSimilar_periodic_diceGroup`,
  `DiceRoll.isSelfSimilar_const_diceGroup`: shift invariance of directed generators and level dice
  groups, injective block-grouping realization, and self-similarity of $M$-periodic dice groups
  (plus direct $1$-level self-similarity for constant alphabets).
* `tetraDiceRoll`, `isLuckyDDMin_tetraDiceRoll`, `tetraDiceGroup_mulEquiv_tetraGroup`: realization
  of the tetrahedron group as a lucky **DDmin** dice group with explicit group isomorphism.
* `c3SqDiceRoll`, `oscillatingC3DiceRoll`, `multiPrime23DiceRoll`,
  `not_isLuckyD_of_p_eq_two_of_N_eq_one`, `not_isLuckyDD_of_c2Sq_of_two_le_N`,
  `c2SqLuckyCounterexample`: concrete witnesses and sharp boundary analyses for cube choices.

## Source correspondence

Formalizes Corollary 8 (self-similar embedding and periodic lucky-roll propagation) and Remark 2
(`dice-3.tex`, `arXiv:2504.00838`, lines 709–732), bridging
Sections 2 and 3 under standard Lean axioms.

## Formalization Notes

In Remark 2, item 3 (`dice-3.tex`, line 728, `arXiv:2504.00838`), the unqualified prose remark
that $H_{i+1} := \mathbf{C}_2^2$ is not acceptable for a lucky dice roll at step $i$ fails when
$N_{i+2} = 1$ (e.g. $H_{i+2} = \mathbf{C}_3$): `c2SqLuckyCounterexample` exhibits a dice roll
with $H_0 = \mathbf{C}_3^2$, $H_1 = \mathbf{C}_2^2$, and $H_2 = \mathbf{C}_3$ satisfying
`IsLuckyDDMin` (and hence `IsLuckyD`) at step `0`. When $N_{i+2} \ge 2$ (in particular whenever
rank-$1$ cubes such as $\mathbf{C}_2$ are avoided in a $2$-group), condition **DD** is indeed
impossible for $H_{i+1} = \mathbf{C}_2^2$, proved in `not_isLuckyDD_of_c2Sq_of_two_le_N`.
-/

public section

namespace Papers.arxiv_2504_00838

open TreeAut

/-! ### 1. Cube Isomorphisms and $M$-Periodic Dice Constructions -/

/-- Canonical basis-preserving group isomorphism `DiceCube p₁ n₁ ≃* DiceCube p₂ n₂` along
equalities of primes and dimensions. -/
def diceCubeCast {p₁ p₂ n₁ n₂ : ℕ} (hp : p₁ = p₂) (hn : n₁ = n₂) :
    DiceCube p₁ n₁ ≃* DiceCube p₂ n₂ := by
  subst hp; subst hn; exact MulEquiv.refl _

@[simp]
theorem diceCubeCast_self {p n : ℕ} (hp : p = p) (hn : n = n) (x : DiceCube p n) :
    diceCubeCast hp hn x = x := by rfl

@[simp]
theorem diceCubeCast_symm {p₁ p₂ n₁ n₂ : ℕ} (hp : p₁ = p₂) (hn : n₁ = n₂) :
    (diceCubeCast hp hn).symm = diceCubeCast hp.symm hn.symm := by
  subst hp; subst hn; rfl

@[simp]
theorem diceCubeCast_trans {p₁ p₂ p₃ n₁ n₂ n₃ : ℕ}
    (hp₁ : p₁ = p₂) (hn₁ : n₁ = n₂) (hp₂ : p₂ = p₃) (hn₂ : n₂ = n₃) (x : DiceCube p₁ n₁) :
    diceCubeCast hp₂ hn₂ (diceCubeCast hp₁ hn₁ x) =
      diceCubeCast (hp₁.trans hp₂) (hn₁.trans hn₂) x := by
  subst hp₁; subst hn₁; subst hp₂; subst hn₂; rfl

@[simp]
theorem diceCubeCast_cubeBasis {p₁ p₂ n₁ n₂ : ℕ} (hp : p₁ = p₂) (hn : n₁ = n₂) (j : Fin n₁) :
    diceCubeCast hp hn (cubeBasis p₁ n₁ j) = cubeBasis p₂ n₂ (Fin.cast hn j) := by
  subst hp; subst hn; rfl

theorem map_diceCubeCast_cubeLine {p₁ p₂ n₁ n₂ : ℕ} (hp : p₁ = p₂) (hn : n₁ = n₂)
    (h : DiceCube p₁ n₁) :
    (cubeLine p₁ n₁ h).map (diceCubeCast hp hn).toMonoidHom =
      cubeLine p₂ n₂ (diceCubeCast hp hn h) := by
  subst hp; subst hn; ext x; simp [cubeLine_def]

/-- Two prime-power elementary abelian cubes of positive dimension are isomorphic as groups only if
their primes and dimensions coincide. -/
theorem eq_prime_and_dim_of_diceCube_mulEquiv {p₁ n₁ p₂ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hn₁ : 0 < n₁) (hp₂ : p₂.Prime) (_ : 0 < n₂)
    (hne : Nonempty (DiceCube p₁ n₁ ≃* DiceCube p₂ n₂)) : p₁ = p₂ ∧ n₁ = n₂ := by
  rcases hne with ⟨e⟩
  have hcard : p₁ ^ n₁ = p₂ ^ n₂ := by
    rw [← natCard_diceCube hp₁, ← natCard_diceCube hp₂]
    exact Nat.card_congr e.toEquiv
  have hp_eq : p₁ = p₂ := by
    have hdvd : p₁ ∣ p₂ ^ n₂ := hcard ▸ dvd_pow_self p₁ (Nat.ne_of_gt hn₁)
    exact ((Nat.Prime.dvd_iff_eq hp₂ hp₁.ne_one).mp (hp₁.dvd_of_dvd_pow hdvd)).symm
  subst hp_eq
  exact ⟨rfl, Nat.pow_right_injective hp₁.two_le hcard⟩

namespace DiceRoll

/-- If `R.alphabet (i + M)` and `R.alphabet i` are isomorphic as groups, then both the primes and
the cube dimensions agree: `R.p (i + M) = R.p i` and `R.N (i + M) = R.N i`. -/
theorem eq_p_and_N_of_mulEquiv (R : DiceRoll) {i M : ℕ}
    (h : Nonempty (R.alphabet (i + M) ≃* R.alphabet i)) :
    R.p (i + M) = R.p i ∧ R.N (i + M) = R.N i :=
  eq_prime_and_dim_of_diceCube_mulEquiv
    (R.prime_p (i + M)) (R.pos_N (i + M)) (R.prime_p i) (R.pos_N i) h

/-- Dimension equality `(i + M) + 1` to `i + 1` extracted from `hN : ∀ i, R.N (i + M) = R.N i`. -/
theorem N_add_period_succ (R : DiceRoll) {M : ℕ} (hN : ∀ i, R.N (i + M) = R.N i) (i : ℕ) :
    R.N (i + M + 1) = R.N (i + 1) := by
  simpa [Nat.add_right_comm i M 1] using hN (i + 1)

/-- Canonical basis-preserving isomorphism `R.alphabet (i + M) ≃* R.alphabet i` induced by
periodicity of the prime and dimension sequences. -/
def castAlphabet (R : DiceRoll) {M : ℕ}
    (hp : ∀ i, R.p (i + M) = R.p i) (hN : ∀ i, R.N (i + M) = R.N i) (i : ℕ) :
    R.alphabet (i + M) ≃* R.alphabet i :=
  diceCubeCast (hp i) (hN i)

theorem castAlphabet_def (R : DiceRoll) {M : ℕ}
    (hp : ∀ i, R.p (i + M) = R.p i) (hN : ∀ i, R.N (i + M) = R.N i) (i : ℕ) :
    R.castAlphabet hp hN i = diceCubeCast (hp i) (hN i) := by rfl

@[simp]
theorem castAlphabet_cubeBasis (R : DiceRoll) {M : ℕ}
    (hp : ∀ i, R.p (i + M) = R.p i) (hN : ∀ i, R.N (i + M) = R.N i)
    (i : ℕ) (j : Fin (R.N (i + M))) :
    R.castAlphabet hp hN i (cubeBasis (R.p (i + M)) (R.N (i + M)) j) =
      cubeBasis (R.p i) (R.N i) (Fin.cast (hN i) j) :=
  diceCubeCast_cubeBasis (hp i) (hN i) j

@[simp]
theorem castAlphabet_symm_cubeBasis (R : DiceRoll) {M : ℕ}
    (hp : ∀ i, R.p (i + M) = R.p i) (hN : ∀ i, R.N (i + M) = R.N i)
    (i : ℕ) (j : Fin (R.N i)) :
    (R.castAlphabet hp hN i).symm (cubeBasis (R.p i) (R.N i) j) =
      cubeBasis (R.p (i + M)) (R.N (i + M)) (Fin.cast (hN i).symm j) := by
  simp [castAlphabet_def]

/-- Periodicity of a dice group construction with period `M ≥ 1`: the cubes and indexed defining
points repeat modulo `M` under the canonical basis-preserving cube isomorphism. -/
def IsPeriodic (R : DiceRoll) (M : ℕ) : Prop :=
  0 < M ∧ ∃ (hp : ∀ i, R.p (i + M) = R.p i) (hN : ∀ i, R.N (i + M) = R.N i),
    ∀ (i : ℕ) (j : Fin (R.N (i + 1))),
      R.castAlphabet hp hN i (R.y (i + M) (Fin.cast (R.N_add_period_succ hN i).symm j)) = R.y i j

theorem isPeriodic_def (R : DiceRoll) (M : ℕ) :
    R.IsPeriodic M =
      (0 < M ∧ ∃ (hp : ∀ i, R.p (i + M) = R.p i) (hN : ∀ i, R.N (i + M) = R.N i),
        ∀ (i : ℕ) (j : Fin (R.N (i + 1))),
          R.castAlphabet hp hN i (R.y (i + M) (Fin.cast (R.N_add_period_succ hN i).symm j)) =
            R.y i j) := by rfl

theorem isPeriodic_iff (R : DiceRoll) (M : ℕ) :
    R.IsPeriodic M ↔
      0 < M ∧ ∃ (hp : ∀ i, R.p (i + M) = R.p i) (hN : ∀ i, R.N (i + M) = R.N i),
        ∀ (i : ℕ) (j : Fin (R.N (i + 1))),
          R.castAlphabet hp hN i (R.y (i + M) (Fin.cast (R.N_add_period_succ hN i).symm j)) =
            R.y i j := by rfl

/-- Finite set of primes occurring in the first `M` levels of a dice roll. -/
def periodicPrimeSet (R : DiceRoll) (M : ℕ) : Finset ℕ := (Finset.range M).image R.p

theorem periodicPrimeSet_def (R : DiceRoll) (M : ℕ) :
    R.periodicPrimeSet M = (Finset.range M).image R.p := by rfl

theorem prime_of_mem_periodicPrimeSet (R : DiceRoll) {M q : ℕ}
    (hq : q ∈ R.periodicPrimeSet M) : q.Prime := by
  rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩; exact R.prime_p i

theorem p_add_mul_period (R : DiceRoll) {M : ℕ} (hp : ∀ i, R.p (i + M) = R.p i) (r k : ℕ) :
    R.p (r + k * M) = R.p r := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, hp, ih]

theorem p_mem_periodicPrimeSet (R : DiceRoll) {M : ℕ} (hM : 0 < M)
    (hp : ∀ i, R.p (i + M) = R.p i) (i : ℕ) : R.p i ∈ R.periodicPrimeSet M := by
  rw [periodicPrimeSet_def, Finset.mem_image]
  refine ⟨i % M, Finset.mem_range.mpr (Nat.mod_lt i hM), ?_⟩
  have hdiv : i = i % M + (i / M) * M := by
    have h := Nat.mod_add_div i M; rw [Nat.mul_comm] at h; exact h.symm
  conv_rhs => rw [hdiv]
  exact (R.p_add_mul_period hp (i % M) (i / M)).symm

theorem mem_periodicPrimeSet_of_isPeriodic (R : DiceRoll) {M : ℕ} (hper : R.IsPeriodic M)
    (i : ℕ) : R.p i ∈ R.periodicPrimeSet M := by
  rcases hper with ⟨hM, hp, _, _⟩; exact R.p_mem_periodicPrimeSet hM hp i

/-! ### 2. Periodicity of Faces and Lucky Dice Rolls -/

private lemma nextFace_castLevel (R : DiceRoll) {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (F : Subgroup (R.alphabet m₁)) :
    (R.nextFace m₁ F).map
        (diceCubeCast (congrArg R.p (congrArg (· + 1) hm))
          (congrArg R.N (congrArg (· + 1) hm))).toMonoidHom =
      R.nextFace m₂
        (F.map (diceCubeCast (congrArg R.p hm) (congrArg R.N hm)).toMonoidHom) := by
  subst hm
  have hid1 : (diceCubeCast (rfl : R.p (m₁ + 1) = R.p (m₁ + 1))
      (rfl : R.N (m₁ + 1) = R.N (m₁ + 1))).toMonoidHom = MonoidHom.id _ := by ext x; rfl
  have hid0 : (diceCubeCast (rfl : R.p m₁ = R.p m₁)
      (rfl : R.N m₁ = R.N m₁)).toMonoidHom = MonoidHom.id _ := by ext x; rfl
  rw [hid1, hid0, Subgroup.map_id, Subgroup.map_id]

private lemma y_castLevel (R : DiceRoll) {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (j : Fin (R.N (m₂ + 1))) :
    diceCubeCast (congrArg R.p hm) (congrArg R.N hm)
        (R.y m₁ (Fin.cast (congrArg R.N (congrArg (· + 1) hm.symm)) j)) = R.y m₂ j := by
  subst hm; rfl

theorem map_castAlphabet_nextFace (R : DiceRoll) {M : ℕ}
    (hp : ∀ i, R.p (i + M) = R.p i) (hN : ∀ i, R.N (i + M) = R.N i)
    (hy : ∀ (i : ℕ) (j : Fin (R.N (i + 1))),
      R.castAlphabet hp hN i (R.y (i + M) (Fin.cast (R.N_add_period_succ hN i).symm j)) = R.y i j)
    (m : ℕ) (F : Subgroup (R.alphabet (m + M))) :
    (R.nextFace (m + M) F).map
        (diceCubeCast (by simpa [Nat.add_right_comm m M 1] using hp (m + 1))
          (R.N_add_period_succ hN m)).toMonoidHom =
      R.nextFace m (F.map (R.castAlphabet hp hN m).toMonoidHom) := by
  rw [nextFace_def, nextFace_def, MonoidHom.map_closure]; congr 1; ext a
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨b, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨Fin.cast (R.N_add_period_succ hN m) j,
      ⟨R.y (m + M) j, hj, by simpa using hy m (Fin.cast (R.N_add_period_succ hN m) j)⟩, by simp⟩
  · rintro ⟨j, ⟨z, hzF, hzy⟩, rfl⟩
    let j' : Fin (R.N (m + M + 1)) := Fin.cast (R.N_add_period_succ hN m).symm j
    have hyj' : R.y (m + M) j' = z :=
      (R.castAlphabet hp hN m).injective (by simpa [j'] using (hy m j).trans hzy.symm)
    exact ⟨cubeBasis (R.p (m + M + 1)) (R.N (m + M + 1)) j', ⟨j', hyj' ▸ hzF, rfl⟩, by simp [j']⟩

theorem map_castAlphabet_faceSeq (R : DiceRoll) {M : ℕ}
    (hp : ∀ i, R.p (i + M) = R.p i) (hN : ∀ i, R.N (i + M) = R.N i)
    (hy : ∀ (i : ℕ) (j : Fin (R.N (i + 1))),
      R.castAlphabet hp hN i (R.y (i + M) (Fin.cast (R.N_add_period_succ hN i).symm j)) = R.y i j)
    (i : ℕ) (F₀ : Subgroup (R.alphabet (i + M))) (k : ℕ) :
    (R.faceSeq (i + M) F₀ k).map
        (diceCubeCast (by simpa [Nat.add_right_comm i M k] using hp (i + k))
          (by simpa [Nat.add_right_comm i M k] using hN (i + k))).toMonoidHom =
      R.faceSeq i (F₀.map (R.castAlphabet hp hN i).toMonoidHom) k := by
  induction k with
  | zero => simp [castAlphabet_def]
  | succ k ih =>
    rw [faceSeq_succ, faceSeq_succ, ← ih]
    have hm : i + M + k = i + k + M := Nat.add_right_comm i M k
    have hcast := R.nextFace_castLevel hm (R.faceSeq (i + M) F₀ k)
    have hstep := R.map_castAlphabet_nextFace hp hN hy (i + k)
      ((R.faceSeq (i + M) F₀ k).map
        (diceCubeCast (congrArg R.p hm) (congrArg R.N hm)).toMonoidHom)
    have hcomp1 :
        ((R.faceSeq (i + M) F₀ k).map
          (diceCubeCast (congrArg R.p hm) (congrArg R.N hm)).toMonoidHom).map
          (R.castAlphabet hp hN (i + k)).toMonoidHom =
        (R.faceSeq (i + M) F₀ k).map
          (diceCubeCast (by simpa [Nat.add_right_comm i M k] using hp (i + k))
            (by simpa [Nat.add_right_comm i M k] using hN (i + k))).toMonoidHom := by
      rw [Subgroup.map_map]; congr 1; ext x; simp [castAlphabet_def]
    rw [hcomp1] at hstep; rw [← hstep, ← hcast, Subgroup.map_map]; congr 1; ext x; simp

theorem definingInFace_add_period_eq_empty_iff (R : DiceRoll) {M : ℕ}
    (hp : ∀ i, R.p (i + M) = R.p i) (hN : ∀ i, R.N (i + M) = R.N i)
    (hy : ∀ (i : ℕ) (j : Fin (R.N (i + 1))),
      R.castAlphabet hp hN i (R.y (i + M) (Fin.cast (R.N_add_period_succ hN i).symm j)) = R.y i j)
    (i : ℕ) (F₀ : Subgroup (R.alphabet (i + M))) (k : ℕ) :
    R.definingInFace (i + M) F₀ k = ∅ ↔
      R.definingInFace i (F₀.map (R.castAlphabet hp hN i).toMonoidHom) k = ∅ := by
  let e_k : R.alphabet (i + M + k) ≃* R.alphabet (i + k) :=
    diceCubeCast (by simpa [Nat.add_right_comm i M k] using hp (i + k))
      (by simpa [Nat.add_right_comm i M k] using hN (i + k))
  have hm : i + M + k = i + k + M := Nat.add_right_comm i M k
  have hN_succ : R.N (i + M + k + 1) = R.N (i + k + 1) := by
    simpa [Nat.add_right_comm i M k] using R.N_add_period_succ hN (i + k)
  have hy_k : ∀ j : Fin (R.N (i + k + 1)),
      e_k (R.y (i + M + k) (Fin.cast hN_succ.symm j)) = R.y (i + k) j := fun j ↦ by
    have h1 := R.y_castLevel hm (Fin.cast (R.N_add_period_succ hN (i + k)).symm j)
    have hfin : Fin.cast (congrArg R.N (congrArg (· + 1) hm.symm))
        (Fin.cast (R.N_add_period_succ hN (i + k)).symm j) = Fin.cast hN_succ.symm j := rfl
    rw [hfin] at h1
    simpa [e_k, castAlphabet_def] using
      (congrArg (R.castAlphabet hp hN (i + k)) h1).trans (hy (i + k) j)
  have hface := R.map_castAlphabet_faceSeq hp hN hy i F₀ k
  simp only [definingInFace_def, Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff,
    SetLike.mem_coe, mem_definingSet_iff]
  constructor
  · rintro H _ ⟨⟨j, rfl⟩, hxF⟩
    let j' : Fin (R.N (i + M + k + 1)) := Fin.cast hN_succ.symm j
    rw [← hface] at hxF; rcases hxF with ⟨z, hzF, hze⟩
    exact H (R.y (i + M + k) j') ⟨⟨j', rfl⟩, (e_k.injective (hze.trans (hy_k j).symm)) ▸ hzF⟩
  · rintro H _ ⟨⟨j', rfl⟩, hzF⟩
    let j : Fin (R.N (i + k + 1)) := Fin.cast hN_succ j'
    have hmem : R.y (i + k) j ∈ R.faceSeq i (F₀.map (R.castAlphabet hp hN i).toMonoidHom) k := by
      rw [← hface]; exact ⟨R.y (i + M + k) j', hzF, by simpa [j] using hy_k j⟩
    exact H (R.y (i + k) j) ⟨⟨j, rfl⟩, hmem⟩

private lemma definingInFace_cubeLine_add_period_iff (R : DiceRoll) {M : ℕ}
    (hp : ∀ i, R.p (i + M) = R.p i) (hN : ∀ i, R.N (i + M) = R.N i)
    (hy : ∀ (i : ℕ) (j : Fin (R.N (i + 1))),
      R.castAlphabet hp hN i (R.y (i + M) (Fin.cast (R.N_add_period_succ hN i).symm j)) = R.y i j)
    (i k : ℕ) (h' : R.alphabet (i + M)) :
    R.definingInFace (i + M) (cubeLine (R.p (i + M)) (R.N (i + M)) h') k = ∅ ↔
      R.definingInFace i (cubeLine (R.p i) (R.N i) (R.castAlphabet hp hN i h')) k = ∅ := by
  have hline : (cubeLine (R.p (i + M)) (R.N (i + M)) h').map (R.castAlphabet hp hN i).toMonoidHom =
      cubeLine (R.p i) (R.N i) (R.castAlphabet hp hN i h') :=
    map_diceCubeCast_cubeLine (hp i) (hN i) h'
  rw [R.definingInFace_add_period_eq_empty_iff hp hN hy i _ k, hline]

/-- For an `M`-periodic dice roll, lucky condition **D** is invariant under shifting by `M`. -/
theorem isLuckyD_add_period (R : DiceRoll) {M : ℕ} (hper : R.IsPeriodic M) (i : ℕ) :
    IsLuckyD R (i + M) ↔ IsLuckyD R i := by
  rcases hper with ⟨_, hp, hN, hy⟩; rw [isLuckyD_iff, isLuckyD_iff]
  constructor
  · intro hL h hh
    let h' := (R.castAlphabet hp hN i).symm h
    have hh' : h' ≠ 1 := fun h1 ↦ hh (by simpa [h'] using congrArg (R.castAlphabet hp hN i) h1)
    obtain ⟨k, hk⟩ := hL h' hh'
    exact ⟨k, by simpa [h'] using (R.definingInFace_cubeLine_add_period_iff hp hN hy i k h').mp hk⟩
  · intro hL h' hh'
    have hh : R.castAlphabet hp hN i h' ≠ 1 := fun h1 ↦
      hh' ((R.castAlphabet hp hN i).injective (h1.trans (map_one _).symm))
    obtain ⟨k, hk⟩ := hL _ hh
    exact ⟨k, (R.definingInFace_cubeLine_add_period_iff hp hN hy i k h').mpr hk⟩

theorem isLuckyDD_add_period (R : DiceRoll) {M : ℕ} (hper : R.IsPeriodic M) (i : ℕ) :
    IsLuckyDD R (i + M) ↔ IsLuckyDD R i := by
  rcases hper with ⟨_, hp, hN, hy⟩; rw [isLuckyDD_iff, isLuckyDD_iff]
  constructor
  · intro hL h hh
    let h' := (R.castAlphabet hp hN i).symm h
    have hh' : h' ≠ 1 := fun h1 ↦ hh (by simpa [h'] using congrArg (R.castAlphabet hp hN i) h1)
    simpa [h'] using (R.definingInFace_cubeLine_add_period_iff hp hN hy i 1 h').mp (hL h' hh')
  · intro hL h' hh'
    have hh : R.castAlphabet hp hN i h' ≠ 1 := fun h1 ↦
      hh' ((R.castAlphabet hp hN i).injective (h1.trans (map_one _).symm))
    exact (R.definingInFace_cubeLine_add_period_iff hp hN hy i 1 h').mpr (hL _ hh)

theorem isLuckyD_add_mul_period (R : DiceRoll) {M : ℕ} (hper : R.IsPeriodic M)
    {i₀ : ℕ} (hlucky : IsLuckyD R i₀) (k : ℕ) : IsLuckyD R (i₀ + k * M) := by
  induction k with
  | zero => simpa using hlucky
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]; exact (R.isLuckyD_add_period hper (i₀ + k * M)).mpr ih

/-- If an `M`-periodic dice roll has at least one lucky roll `i₀`, then infinitely many steps are
lucky rolls (`∀ n, ∃ i ≥ n, IsLuckyD R i`). -/
theorem exists_ge_isLuckyD_of_periodic (R : DiceRoll) {M : ℕ} (hper : R.IsPeriodic M)
    {i₀ : ℕ} (hlucky : IsLuckyD R i₀) (n : ℕ) : ∃ i ≥ n, IsLuckyD R i := by
  refine ⟨i₀ + n * M, ?_, R.isLuckyD_add_mul_period hper hlucky n⟩
  have hle : n * 1 ≤ n * M := Nat.mul_le_mul_left n hper.1; omega

/-! ### 3. Shift Invariance and Canonical Self-Similar Realization -/

/-- Level-shift isomorphism `SphericalTreeAut R.alphabet (k + M) ≃* SphericalTreeAut R.alphabet k`
associated to periodic cube parameters `(hp, hN)`. -/
def shiftAutEquiv (R : DiceRoll) {M : ℕ}
    (hp : ∀ i, R.p (i + M) = R.p i) (hN : ∀ i, R.N (i + M) = R.N i) (k : ℕ) :
    SphericalTreeAut R.alphabet (k + M) ≃* SphericalTreeAut R.alphabet k :=
  SphericalTreeAut.shiftMulEquiv M (fun i ↦ (R.castAlphabet hp hN i).toEquiv) k

theorem shiftAutEquiv_def (R : DiceRoll) {M : ℕ}
    (hp : ∀ i, R.p (i + M) = R.p i) (hN : ∀ i, R.N (i + M) = R.N i) (k : ℕ) :
    R.shiftAutEquiv hp hN k =
      SphericalTreeAut.shiftMulEquiv M (fun i ↦ (R.castAlphabet hp hN i).toEquiv) k := by rfl

private lemma castLevel_basisAut (R : DiceRoll) {m₁ m₂ : ℕ} (hm : m₁ = m₂) (j : Fin (R.N m₁)) :
    SphericalTreeAut.castLevel hm (R.basisAut m₁ j) =
      R.basisAut m₂ (Fin.cast (congrArg R.N hm) j) := by
  subst hm; simp

private lemma castLevel_directedAut (R : DiceRoll) {m₁ m₂ : ℕ} (hm : m₁ = m₂) :
    SphericalTreeAut.castLevel hm (R.directedAut m₁) = R.directedAut m₂ := by
  subst hm; simp

theorem shift_rootedHom (R : DiceRoll) {M : ℕ}
    (hp : ∀ i, R.p (i + M) = R.p i) (hN : ∀ i, R.N (i + M) = R.N i)
    (k : ℕ) (h : R.alphabet (k + M)) :
    R.shiftAutEquiv hp hN k (R.rootedHom (k + M) h) =
      R.rootedHom k (R.castAlphabet hp hN k h) := by
  apply SphericalTreeAut.ext_wreath
  · ext y
    rw [shiftAutEquiv_def, SphericalTreeAut.firstLevelPerm_shiftMulEquiv,
      firstLevelPerm_rootedHom, firstLevelPerm_rootedHom]
    simp [Equiv.permCongr_apply]
  · intro y
    obtain ⟨x, rfl⟩ := (R.castAlphabet hp hN k).toEquiv.surjective y
    rw [shiftAutEquiv_def, SphericalTreeAut.restrictLetter_shiftMulEquiv,
      restrictLetter_rootedHom, map_one, map_one]
    exact (R.restrictLetter_rootedHom k _ _).symm

theorem shift_basisAut (R : DiceRoll) {M : ℕ}
    (hp : ∀ i, R.p (i + M) = R.p i) (hN : ∀ i, R.N (i + M) = R.N i)
    (k : ℕ) (j : Fin (R.N k)) :
    R.shiftAutEquiv hp hN k (R.basisAut (k + M) (Fin.cast (hN k).symm j)) = R.basisAut k j := by
  rw [basisAut_def, R.shift_rootedHom hp hN k, castAlphabet_cubeBasis]; simp [basisAut_def]

/-- Under an `M`-periodic dice construction, the level-shift isomorphism sends the directed
automorphism `R.directedAut (k + M)` to `R.directedAut k`. -/
theorem shift_directedAut (R : DiceRoll) {M : ℕ}
    (hp : ∀ i, R.p (i + M) = R.p i) (hN : ∀ i, R.N (i + M) = R.N i)
    (hy : ∀ (i : ℕ) (j : Fin (R.N (i + 1))),
      R.castAlphabet hp hN i (R.y (i + M) (Fin.cast (R.N_add_period_succ hN i).symm j)) = R.y i j)
    (k : ℕ) :
    R.shiftAutEquiv hp hN k (R.directedAut (k + M)) = R.directedAut k := by
  suffices ∀ (n k : ℕ) (v : SphericalWord R.alphabet k), v.length = n →
      R.shiftAutEquiv hp hN k (R.directedAut (k + M)) v = R.directedAut k v by
    ext v; exact this v.length k v rfl
  intro n; induction n with
  | zero => intro k v hv; rw [SphericalWord.length_eq_zero_iff.mp hv]; simp
  | succ n ih =>
    intro k v hv; cases v with
    | nil => simp at hv
    | cons y w =>
      have hw : w.length = n := Nat.succ.inj (by simpa using hv)
      obtain ⟨x, rfl⟩ := (R.castAlphabet hp hN k).toEquiv.surjective y
      rw [SphericalTreeAut.apply_cons, SphericalTreeAut.apply_cons]
      have hperm : (R.shiftAutEquiv hp hN k (R.directedAut (k + M))).firstLevelPerm = 1 := by
        rw [shiftAutEquiv_def, SphericalTreeAut.firstLevelPerm_shiftMulEquiv,
          firstLevelPerm_directedAut]; ext z; simp [Equiv.permCongr_apply]
      rw [hperm, firstLevelPerm_directedAut, Equiv.Perm.one_apply]; congr 1
      rw [shiftAutEquiv_def, SphericalTreeAut.restrictLetter_shiftMulEquiv, ← shiftAutEquiv_def]
      by_cases hx1 : x = 1
      · subst hx1
        have he1 : (R.castAlphabet hp hN k).toEquiv 1 = 1 := map_one (R.castAlphabet hp hN k)
        rw [he1, restrictLetter_directedAut_one, restrictLetter_directedAut_one,
          R.castLevel_directedAut (Nat.add_right_comm k M 1)]
        exact ih (k + 1) w hw
      · by_cases hxy : x ∈ R.definingSet (k + M)
        · rcases (mem_definingSet_iff R (k + M) x).mp hxy with ⟨j', rfl⟩
          let j : Fin (R.N (k + 1)) := Fin.cast (R.N_add_period_succ hN k) j'
          have hyj : (R.castAlphabet hp hN k).toEquiv (R.y (k + M) j') = R.y k j := by
            simpa [j] using hy k j
          rw [hyj, restrictLetter_directedAut_y, restrictLetter_directedAut_y,
            R.castLevel_basisAut (Nat.add_right_comm k M 1)]
          have hfin : Fin.cast (congrArg R.N (Nat.add_right_comm k M 1)) j' =
              Fin.cast (hN (k + 1)).symm j := rfl
          rw [hfin, R.shift_basisAut hp hN (k + 1) j]
        · have hy1 : (R.castAlphabet hp hN k).toEquiv x ≠ 1 := fun h1 ↦
            hx1 ((R.castAlphabet hp hN k).injective (h1.trans (map_one _).symm))
          have hy_not : (R.castAlphabet hp hN k).toEquiv x ∉ R.definingSet k := fun hmem ↦ by
            rcases (mem_definingSet_iff R k _).mp hmem with ⟨j, hj⟩
            let j' : Fin (R.N (k + M + 1)) := Fin.cast (R.N_add_period_succ hN k).symm j
            have hx_eq : x = R.y (k + M) j' :=
              (R.castAlphabet hp hN k).injective ((hj.symm).trans (hy k j).symm)
            exact hxy (hx_eq ▸ R.y_mem_definingSet (k + M) j')
          rw [R.restrictLetter_directedAut_other (k + M) hx1 hxy,
            R.restrictLetter_directedAut_other k hy1 hy_not, map_one, map_one]

/-- Under an `M`-periodic dice construction, the level-shift isomorphism maps the level-`(k + M)`
dice group `R.groupAt (k + M)` onto `R.groupAt k`. -/
theorem map_shift_groupAt (R : DiceRoll) {M : ℕ}
    (hp : ∀ i, R.p (i + M) = R.p i) (hN : ∀ i, R.N (i + M) = R.N i)
    (hy : ∀ (i : ℕ) (j : Fin (R.N (i + 1))),
      R.castAlphabet hp hN i (R.y (i + M) (Fin.cast (R.N_add_period_succ hN i).symm j)) = R.y i j)
    (k : ℕ) :
    (R.groupAt (k + M)).map (R.shiftAutEquiv hp hN k).toMonoidHom = R.groupAt k := by
  rw [groupAt_def, groupAt_def, MonoidHom.map_closure]; congr 1; ext g
  simp only [Set.mem_image, Set.mem_insert_iff, mem_basisAutSet_iff, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨f, rfl | ⟨j', rfl⟩, rfl⟩
    · left; exact R.shift_directedAut hp hN hy k
    · right; let j : Fin (R.N k) := Fin.cast (hN k) j'
      exact ⟨j, by simpa [j] using (R.shift_basisAut hp hN k j).symm⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨R.directedAut (k + M), Or.inl rfl, R.shift_directedAut hp hN hy k⟩
    · exact ⟨R.basisAut (k + M) (Fin.cast (hN k).symm j),
        Or.inr ⟨_, rfl⟩, R.shift_basisAut hp hN k j⟩

private lemma mem_groupAt_castLevel (R : DiceRoll) {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {g : SphericalTreeAut R.alphabet m₁} (hg : g ∈ R.groupAt m₁) :
    SphericalTreeAut.castLevel hm g ∈ R.groupAt m₂ := by
  subst hm; simpa using hg

theorem restrictPrefix_mem_groupAt (R : DiceRoll) :
    ∀ {n k : ℕ} {g : SphericalTreeAut R.alphabet k} (_ : g ∈ R.groupAt k)
      (v : SphericalPrefix R.alphabet k n), g.restrictPrefix v ∈ R.groupAt (k + n)
  | 0, _, _, hg, .nil => by simpa using hg
  | _ + 1, k, _, hg, .cons x v => by
    rw [SphericalTreeAut.restrictPrefix_cons]
    exact R.mem_groupAt_castLevel (Nat.add_right_comm k 1 _)
      (R.restrictPrefix_mem_groupAt (R.restrictLetter_mem_groupAt_succ k hg x) v)

/-- Canonical `M`-block tree homomorphism embedding `SphericalTreeAut R.alphabet 0` into the
regular rooted tree automorphism group `TreeAut (SphericalPrefix R.alphabet 0 M)`. -/
def periodicBlockHom (R : DiceRoll) {M : ℕ} (hM : 0 < M)
    (hp : ∀ i, R.p (i + M) = R.p i) (hN : ∀ i, R.N (i + M) = R.N i) :
    SphericalTreeAut R.alphabet 0 →* TreeAut (SphericalPrefix R.alphabet 0 M) :=
  SphericalTreeAut.blockHom M hM (fun i ↦ (R.castAlphabet hp hN i).toEquiv)

theorem periodicBlockHom_def (R : DiceRoll) {M : ℕ} (hM : 0 < M)
    (hp : ∀ i, R.p (i + M) = R.p i) (hN : ∀ i, R.N (i + M) = R.N i) :
    R.periodicBlockHom hM hp hN =
      SphericalTreeAut.blockHom M hM (fun i ↦ (R.castAlphabet hp hN i).toEquiv) := by rfl

theorem periodicBlockHom_injective (R : DiceRoll) {M : ℕ} (hM : 0 < M)
    (hp : ∀ i, R.p (i + M) = R.p i) (hN : ∀ i, R.N (i + M) = R.N i) :
    Function.Injective (R.periodicBlockHom hM hp hN) :=
  SphericalTreeAut.blockHom_injective M hM (fun i ↦ (R.castAlphabet hp hN i).toEquiv)

/-- Canonical group isomorphism identifying `R.group` with its image in the regular rooted tree
automorphism group `TreeAut (SphericalPrefix R.alphabet 0 M)`. -/
noncomputable def periodicDiceGroupEquiv (R : DiceRoll) {M : ℕ} (hM : 0 < M)
    (hp : ∀ i, R.p (i + M) = R.p i) (hN : ∀ i, R.N (i + M) = R.N i) :
    R.group ≃* R.group.map (R.periodicBlockHom hM hp hN) :=
  Subgroup.equivMapOfInjective R.group (R.periodicBlockHom hM hp hN)
    (R.periodicBlockHom_injective hM hp hN)

/-- If a dice group construction is `M`-periodic with witness `(hM, hp, hN, hy)`, then the
canonical `M`-block image of `R.group` in `TreeAut (SphericalPrefix R.alphabet 0 M)` is
self-similar. -/
theorem isSelfSimilar_periodic_diceGroup (R : DiceRoll) {M : ℕ} (hM : 0 < M)
    (hp : ∀ i, R.p (i + M) = R.p i) (hN : ∀ i, R.N (i + M) = R.N i)
    (hy : ∀ (i : ℕ) (j : Fin (R.N (i + 1))),
      R.castAlphabet hp hN i (R.y (i + M) (Fin.cast (R.N_add_period_succ hN i).symm j)) =
        R.y i j) :
    TreeAut.IsSelfSimilar (R.group.map (R.periodicBlockHom hM hp hN)) := by
  apply SphericalTreeAut.isSelfSimilar_map_blockHom M hM
    (fun i ↦ (R.castAlphabet hp hN i).toEquiv) R.group
  intro g hg v; rw [group_def] at hg ⊢; rw [← R.map_shift_groupAt hp hN hy 0]
  exact ⟨g.restrictPrefix v, R.restrictPrefix_mem_groupAt hg v, rfl⟩

/-- Existential self-similarity directly from `R.IsPeriodic M`: there exists an injective
tree-automorphism homomorphism `Φ` onto a self-similar subgroup of
`TreeAut (SphericalPrefix R.alphabet 0 M)` isomorphic to `R.group`. -/
theorem exists_selfSimilar_realization_of_isPeriodic (R : DiceRoll) {M : ℕ}
    (hper : R.IsPeriodic M) :
    ∃ Φ : SphericalTreeAut R.alphabet 0 →* TreeAut (SphericalPrefix R.alphabet 0 M),
      Function.Injective Φ ∧ TreeAut.IsSelfSimilar (R.group.map Φ) ∧
      Nonempty (R.group ≃* R.group.map Φ) := by
  rcases hper with ⟨hM, hp, hN, hy⟩
  exact ⟨R.periodicBlockHom hM hp hN, R.periodicBlockHom_injective hM hp hN,
    R.isSelfSimilar_periodic_diceGroup hM hp hN hy, ⟨R.periodicDiceGroupEquiv hM hp hN⟩⟩

/-- Direct single-letter regular rooted tree isomorphism for a period-`1` (constant-alphabet) dice
roll `R`, identifying `SphericalTreeAut R.alphabet k` with `TreeAut (R.alphabet 0)`. -/
def constAutEquiv (R : DiceRoll)
    (hp0 : ∀ i, R.p i = R.p 0) (hN0 : ∀ i, R.N i = R.N 0) (k : ℕ) :
    SphericalTreeAut R.alphabet k ≃* TreeAut (R.alphabet 0) :=
  (SphericalTreeAut.congrMulEquiv (fun i ↦ (diceCubeCast (hp0 i) (hN0 i)).toEquiv) k).trans
    (SphericalTreeAut.constMulEquiv (R.alphabet 0) k)

private lemma restrictLetter_constAutEquiv (R : DiceRoll)
    (hp0 : ∀ i, R.p i = R.p 0) (hN0 : ∀ i, R.N i = R.N 0) (k : ℕ)
    (g : SphericalTreeAut R.alphabet k) (a : R.alphabet 0) :
    (R.constAutEquiv hp0 hN0 k g).restrictLetter a =
      R.constAutEquiv hp0 hN0 (k + 1)
        (g.restrictLetter ((diceCubeCast (hp0 k) (hN0 k)).symm a)) := by
  simp only [constAutEquiv, MulEquiv.trans_apply, SphericalTreeAut.restrictLetter_constMulEquiv]
  congr 1
  simpa using SphericalTreeAut.restrictLetter_congrMulEquiv
    (fun i ↦ (diceCubeCast (hp0 i) (hN0 i)).toEquiv) k g
    ((diceCubeCast (hp0 k) (hN0 k)).symm a)

/-- Direct `1`-level self-similarity on `TreeAut (R.alphabet 0)` for a constant-alphabet dice roll
whose defining points are independent of `i`. -/
theorem isSelfSimilar_const_diceGroup (R : DiceRoll)
    (hp0 : ∀ i, R.p i = R.p 0) (hN0 : ∀ i, R.N i = R.N 0)
    (hy0 : ∀ (i : ℕ) (j : Fin (R.N 0)),
      diceCubeCast (hp0 i) (hN0 i) (R.y i (Fin.cast (hN0 (i + 1)).symm j)) =
        R.y 0 (Fin.cast (hN0 1).symm j)) :
    TreeAut.IsSelfSimilar (R.group.map (R.constAutEquiv hp0 hN0 0).toMonoidHom) := by
  have hp1 : ∀ i, R.p (i + 1) = R.p i := fun i ↦ (hp0 (i + 1)).trans (hp0 i).symm
  have hN1 : ∀ i, R.N (i + 1) = R.N i := fun i ↦ (hN0 (i + 1)).trans (hN0 i).symm
  have hy1 : ∀ (i : ℕ) (j : Fin (R.N (i + 1))),
      R.castAlphabet hp1 hN1 i (R.y (i + 1) (Fin.cast (R.N_add_period_succ hN1 i).symm j)) =
        R.y i j := fun i j ↦ by
    apply (diceCubeCast (hp0 i) (hN0 i)).injective
    rw [castAlphabet_def, diceCubeCast_trans]
    let j₀ : Fin (R.N 0) := Fin.cast (hN0 (i + 1)) j
    exact (hy0 (i + 1) j₀).trans (hy0 i j₀).symm
  have hcompat : ∀ (k : ℕ) (g : SphericalTreeAut R.alphabet (k + 1)),
      R.constAutEquiv hp0 hN0 (k + 1) g =
        R.constAutEquiv hp0 hN0 k (R.shiftAutEquiv hp1 hN1 k g) := by
    suffices ∀ (n k : ℕ) (g : SphericalTreeAut R.alphabet (k + 1))
        (l : List (R.alphabet 0)), l.length = n →
        R.constAutEquiv hp0 hN0 (k + 1) g l =
          R.constAutEquiv hp0 hN0 k (R.shiftAutEquiv hp1 hN1 k g) l by
      intro k g; ext1 l; exact this l.length k g l rfl
    intro n; induction n with
    | zero => intro k g l hl; rw [List.length_eq_zero_iff.mp hl]; simp
    | succ n ih =>
      intro k g l hl; cases l with
      | nil => simp at hl
      | cons a w =>
        have hw : w.length = n := Nat.succ.inj hl
        rw [TreeAut.apply_cons, TreeAut.apply_cons]
        have hperm :
            (R.constAutEquiv hp0 hN0 (k + 1) g).firstLevelPerm a =
              (R.constAutEquiv hp0 hN0 k (R.shiftAutEquiv hp1 hN1 k g)).firstLevelPerm a := by
          simp only [constAutEquiv, MulEquiv.trans_apply,
            SphericalTreeAut.firstLevelPerm_constMulEquiv,
            SphericalTreeAut.firstLevelPerm_congrMulEquiv, shiftAutEquiv_def,
            SphericalTreeAut.firstLevelPerm_shiftMulEquiv, Equiv.permCongr_apply]
          change diceCubeCast (hp0 (k + 1)) (hN0 (k + 1))
              (g.firstLevelPerm ((diceCubeCast (hp0 (k + 1)) (hN0 (k + 1))).symm a)) =
            diceCubeCast (hp0 k) (hN0 k) (R.castAlphabet hp1 hN1 k
              (g.firstLevelPerm ((R.castAlphabet hp1 hN1 k).symm
                ((diceCubeCast (hp0 k) (hN0 k)).symm a))))
          simp [castAlphabet_def]
        rw [hperm, restrictLetter_constAutEquiv, restrictLetter_constAutEquiv]
        have hs := SphericalTreeAut.restrictLetter_shiftMulEquiv 1
          (fun i ↦ (R.castAlphabet hp1 hN1 i).toEquiv) k g
          ((diceCubeCast (hp0 (k + 1)) (hN0 (k + 1))).symm a)
        have hb : (R.castAlphabet hp1 hN1 k).toEquiv
            ((diceCubeCast (hp0 (k + 1)) (hN0 (k + 1))).symm a) =
            (diceCubeCast (hp0 k) (hN0 k)).symm a := by simp [castAlphabet_def]
        rw [hb] at hs
        have hsh : (R.shiftAutEquiv hp1 hN1 k g).restrictLetter
            ((diceCubeCast (hp0 k) (hN0 k)).symm a) =
            R.shiftAutEquiv hp1 hN1 (k + 1)
              (g.restrictLetter ((diceCubeCast (hp0 (k + 1)) (hN0 (k + 1))).symm a)) := by
          simpa [shiftAutEquiv_def] using hs
        rw [hsh]; congr 1; exact ih (k + 1) _ w hw
  rw [TreeAut.isSelfSimilar_iff_forall_restrictLetter]
  rintro _ ⟨g, hg, rfl⟩ a
  change (R.constAutEquiv hp0 hN0 0 g).restrictLetter a ∈ _
  rw [restrictLetter_constAutEquiv, hcompat 0]
  refine ⟨R.shiftAutEquiv hp1 hN1 0 _, ?_, rfl⟩
  have hg0 : g ∈ R.groupAt 0 := by rwa [← group_def]
  rw [group_def, ← R.map_shift_groupAt hp1 hN1 hy1 0]
  exact ⟨_, R.restrictLetter_mem_groupAt_succ 0 hg0 _, rfl⟩

end DiceRoll

/-! ### 4. Criterion for `IsLuckyDDMin` and Tetrahedron Group Realization -/

private lemma toAdd_diceCubeCast_eq_zero {p₁ p₂ n₁ n₂ : ℕ} (hp : p₁ = p₂) (hn : n₁ = n₂)
    (z : DiceCube p₁ n₁) (a : Fin n₂) (h : Multiplicative.toAdd z (Fin.cast hn.symm a) = 0) :
    Multiplicative.toAdd (diceCubeCast hp hn z) a = 0 := by
  subst hp; subst hn; exact h

/-- Coordinate criterion for `IsLuckyDDMin` at step `i` via explicit prime/dimension casts:
no defining point of level `i` is a non-zero power of another, and every defining point of level
`i + 1` avoids every coordinate axis. -/
private lemma isLuckyDDMin_of_cast {R : DiceRoll} {i : ℕ} (p₀ n₀ p₁ n₁ n₂ : ℕ)
    (hp₀ : R.p i = p₀) (hn₀ : R.N i = n₀)
    (hp₁ : R.p (i + 1) = p₁) (hn₁ : R.N (i + 1) = n₁) (hn₂ : R.N (i + 2) = n₂)
    (v₀ : Fin n₁ → Fin n₀ → ZMod p₀)
    (hv₀ : ∀ j : Fin n₁,
      diceCubeCast hp₀ hn₀ (R.y i (Fin.cast hn₁.symm j)) = Multiplicative.ofAdd (v₀ j))
    (v₁ : Fin n₂ → Fin n₁ → ZMod p₁)
    (hv₁ : ∀ m : Fin n₂,
      diceCubeCast hp₁ hn₁ (R.y (i + 1) (Fin.cast hn₂.symm m)) = Multiplicative.ofAdd (v₁ m))
    (hline : ∀ (j₁ j₂ : Fin n₁) (c : Fin p₀), (c : ℕ) ≠ 0 →
      (c : ℕ) • v₀ j₁ = v₀ j₂ → j₁ = j₂)
    (haxis : ∀ (j : Fin n₁) (m : Fin n₂), ∃ a : Fin n₁, a ≠ j ∧ v₁ m a ≠ 0) :
    IsLuckyDDMin R i := by
  rw [isLuckyDDMin_iff]
  constructor
  · intro h _ j₁ j₂ hj₁ hj₂
    have hp₀_prime : p₀.Prime := hp₀ ▸ R.prime_p i
    have : Fact p₀.Prime := ⟨hp₀_prime⟩
    rcases (mem_cubeLine_iff (R.prime_p i) h (R.y i j₁)).mp hj₁ with ⟨k₁, hk₁⟩
    rcases (mem_cubeLine_iff (R.prime_p i) h (R.y i j₂)).mp hj₂ with ⟨k₂, hk₂⟩
    have hk₁_ne : (k₁ : ℕ) ≠ 0 := fun h0 ↦ R.y_ne_one i j₁ (by rw [hk₁, h0, pow_zero])
    have hk₂_ne : (k₂ : ℕ) ≠ 0 := fun h0 ↦ R.y_ne_one i j₂ (by rw [hk₂, h0, pow_zero])
    let u₁ : Fin n₁ := Fin.cast hn₁ j₁
    let u₂ : Fin n₁ := Fin.cast hn₁ j₂
    let hw : Fin n₀ → ZMod p₀ := Multiplicative.toAdd (diceCubeCast hp₀ hn₀ h)
    have eq1 : v₀ u₁ = (k₁ : ℕ) • hw := by
      have hc := congrArg (diceCubeCast hp₀ hn₀) hk₁; rw [map_pow] at hc
      have hu : R.y i j₁ = R.y i (Fin.cast hn₁.symm u₁) := rfl
      rw [hu, hv₀ u₁] at hc; exact congrArg Multiplicative.toAdd hc
    have eq2 : v₀ u₂ = (k₂ : ℕ) • hw := by
      have hc := congrArg (diceCubeCast hp₀ hn₀) hk₂; rw [map_pow] at hc
      have hu : R.y i j₂ = R.y i (Fin.cast hn₁.symm u₂) := rfl
      rw [hu, hv₀ u₂] at hc; exact congrArg Multiplicative.toAdd hc
    have hk₁_zmod : ((k₁ : ℕ) : ZMod p₀) ≠ 0 := fun hz ↦
      hk₁_ne (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hz) (hp₀ ▸ k₁.isLt))
    have hk₂_zmod : ((k₂ : ℕ) : ZMod p₀) ≠ 0 := fun hz ↦
      hk₂_ne (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hz) (hp₀ ▸ k₂.isLt))
    let c_zmod : ZMod p₀ := ((k₂ : ℕ) : ZMod p₀) * ((k₁ : ℕ) : ZMod p₀)⁻¹
    have hc_ne : c_zmod ≠ 0 := mul_ne_zero hk₂_zmod (inv_ne_zero hk₁_zmod)
    let c : Fin p₀ := ⟨c_zmod.val, c_zmod.val_lt⟩
    have hc_val_ne : (c : ℕ) ≠ 0 := fun h0 ↦ hc_ne ((ZMod.val_eq_zero c_zmod).mp h0)
    have hmul : (c : ℕ) • v₀ u₁ = v₀ u₂ := by
      ext r
      have h1r := congrFun eq1 r; have h2r := congrFun eq2 r
      simp only [Pi.smul_apply, nsmul_eq_mul] at h1r h2r ⊢
      rw [ZMod.natCast_zmod_val c_zmod, h1r, h2r]; dsimp only [c_zmod]
      rw [mul_assoc, ← mul_assoc ((k₁ : ℕ) : ZMod p₀)⁻¹, inv_mul_cancel₀ hk₁_zmod, one_mul]
    exact (Fin.cast_injective hn₁) (hline u₁ u₂ c hc_val_ne hmul)
  · intro j; rw [Set.disjoint_left]; intro x hx hmem
    rcases (DiceRoll.mem_definingSet_iff R (i + 1) x).mp hx with ⟨m, rfl⟩
    have hmem' : R.y (i + 1) m ∈ coordFace (R.p (i + 1)) (R.N (i + 1)) {j} := hmem
    rw [mem_coordFace_iff] at hmem'
    let m₂ : Fin n₂ := Fin.cast hn₂ m
    obtain ⟨a, haj, hane⟩ := haxis (Fin.cast hn₁ j) m₂
    have ha' : Fin.cast hn₁.symm a ∉ ({j} : Finset (Fin (R.N (i + 1)))) := by
      simp only [Finset.mem_singleton]; exact fun heq ↦ haj (congrArg (Fin.cast hn₁) heq)
    have hcast := toAdd_diceCubeCast_eq_zero hp₁ hn₁ (R.y (i + 1) (Fin.cast hn₂.symm m₂)) a
      (hmem' (Fin.cast hn₁.symm a) ha')
    rw [hv₁ m₂] at hcast; exact hane hcast

private def tetraDefiningVec : Fin 3 → Fin 3 → ZMod 2
  | 0 => ![1, 1, 0]
  | 1 => ![1, 0, 1]
  | 2 => ![0, 1, 1]

/-- Constant-alphabet dice roll realizing the tetrahedron group: every cube is
$H_i = \mathbf{C}_2^3$, and the defining points at each level are the three nonidentity red
tetrahedron vertices `(1, 1, 0)`, `(1, 0, 1)`, and `(0, 1, 1)`. -/
def tetraDiceRoll : DiceRoll where
  p _ := 2
  N _ := 3
  prime_p _ := Nat.prime_two
  pos_N _ := by decide
  y _ j := Multiplicative.ofAdd (tetraDefiningVec j)
  y_ne_one _ j := by
    intro h; have h0 := congrArg Multiplicative.toAdd h
    fin_cases j <;> [have := congrFun h0 0; have := congrFun h0 0; have := congrFun h0 1] <;>
      revert this <;> decide
  y_injective _ j₁ j₂ h := by
    have h0 := congrArg Multiplicative.toAdd h
    fin_cases j₁ <;> fin_cases j₂ <;> first
      | rfl
      | (have := congrFun h0 0; revert this; decide)
      | (have := congrFun h0 1; revert this; decide)

@[simp] theorem tetraDiceRoll_p (i : ℕ) : tetraDiceRoll.p i = 2 := by rfl
@[simp] theorem tetraDiceRoll_N (i : ℕ) : tetraDiceRoll.N i = 3 := by rfl

private lemma cast_tetraDiceRoll_y (i : ℕ) (j : Fin 3) :
    diceCubeCast (tetraDiceRoll_p i) (tetraDiceRoll_N i)
      (tetraDiceRoll.y i (Fin.cast (tetraDiceRoll_N (i + 1)).symm j)) =
      Multiplicative.ofAdd (tetraDefiningVec j) := rfl

theorem isPeriodic_tetraDiceRoll : tetraDiceRoll.IsPeriodic 1 :=
  ⟨by decide, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Every step of `tetraDiceRoll` is a lucky dice roll satisfying the strongest minimal condition
`IsLuckyDDMin`. -/
theorem isLuckyDDMin_tetraDiceRoll (i : ℕ) : IsLuckyDDMin tetraDiceRoll i := by
  refine isLuckyDDMin_of_cast 2 3 2 3 3 (tetraDiceRoll_p i) (tetraDiceRoll_N i)
    (tetraDiceRoll_p (i + 1)) (tetraDiceRoll_N (i + 1)) (tetraDiceRoll_N (i + 2))
    tetraDefiningVec (cast_tetraDiceRoll_y i) tetraDefiningVec (cast_tetraDiceRoll_y (i + 1))
    ?_ ?_
  · intro j₁ j₂ c hc hmul
    fin_cases c
    · exact absurd rfl hc
    · fin_cases j₁ <;> fin_cases j₂ <;> first
        | rfl
        | (have h0 := congrFun hmul 0; revert h0; decide)
        | (have h1 := congrFun hmul 1; revert h1; decide)
  · intro j m
    fin_cases j <;> fin_cases m <;>
      first | exact ⟨0, by decide, by decide⟩
            | exact ⟨1, by decide, by decide⟩
            | exact ⟨2, by decide, by decide⟩

theorem isLuckyD_tetraDiceRoll (i : ℕ) : IsLuckyD tetraDiceRoll i :=
  (isLuckyDDMin_tetraDiceRoll i).isLuckyD

private def vec2ToFin8 : (Fin 3 → ZMod 2) → Fin 8 :=
  fun v ↦ ⟨(v 0).val + 2 * (v 1).val + 4 * (v 2).val, by
    have := ZMod.val_lt (v 0); have := ZMod.val_lt (v 1); have := ZMod.val_lt (v 2); omega⟩

private def fin8ToVec2 : Fin 8 → Fin 3 → ZMod 2
  | 0 => ![0, 0, 0] | 1 => ![1, 0, 0] | 2 => ![0, 1, 0] | 3 => ![1, 1, 0]
  | 4 => ![0, 0, 1] | 5 => ![1, 0, 1] | 6 => ![0, 1, 1] | 7 => ![1, 1, 1]

private lemma fin8ToVec2_vec2ToFin8_mat (a b c : ZMod 2) :
    fin8ToVec2 (vec2ToFin8 ![a, b, c]) = ![a, b, c] := by
  ext i; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases i <;> decide

private lemma fin8ToVec2_vec2ToFin8 (v : Fin 3 → ZMod 2) :
    fin8ToVec2 (vec2ToFin8 v) = v := by
  have hv : v = ![v 0, v 1, v 2] := by ext j; fin_cases j <;> rfl
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  exact fin8ToVec2_vec2ToFin8_mat (v 0) (v 1) (v 2)

private lemma vec2ToFin8_fin8ToVec2 (k : Fin 8) : vec2ToFin8 (fin8ToVec2 k) = k := by
  fin_cases k <;> decide

private lemma fin8ToVec2_cubeXor (k s : Fin 8) :
    fin8ToVec2 (cubeXor k s) = fin8ToVec2 k + fin8ToVec2 s := by
  have hx : cubeXor k s = ⟨k.val ^^^ s.val, Nat.xor_lt_two_pow (n := 3) k.isLt s.isLt⟩ :=
    Fin.ext (cubeXor_val k s)
  rw [hx]; ext i; fin_cases k <;> fin_cases s <;> fin_cases i <;> decide

/-- Binary coordinate bijection `DiceCube 2 3 ≃ Fin 8` identifying `(v 0, v 1, v 2)` with
`v 0 + 2 * v 1 + 4 * v 2`. -/
def tetraAlphabetEquiv : DiceCube 2 3 ≃ Fin 8 where
  toFun z := vec2ToFin8 (Multiplicative.toAdd z)
  invFun k := Multiplicative.ofAdd (fin8ToVec2 k)
  left_inv z := Multiplicative.toAdd.injective (fin8ToVec2_vec2ToFin8 (Multiplicative.toAdd z))
  right_inv := vec2ToFin8_fin8ToVec2

/-- Level-`i` alphabet bijection `tetraDiceRoll.alphabet i ≃ Fin 8`. -/
noncomputable def tetraLevelEquiv (i : ℕ) : tetraDiceRoll.alphabet i ≃ Fin 8 :=
  (diceCubeCast (tetraDiceRoll_p i) (tetraDiceRoll_N i)).toEquiv.trans tetraAlphabetEquiv

private lemma tetraLevelEquiv_mul_symm (i : ℕ) (z : tetraDiceRoll.alphabet i) (x : Fin 8) :
    tetraLevelEquiv i (z * (tetraLevelEquiv i).symm x) = cubeXor (tetraLevelEquiv i z) x := by
  let ci := diceCubeCast (tetraDiceRoll_p i) (tetraDiceRoll_N i)
  change tetraAlphabetEquiv (ci (z * ci.symm (tetraAlphabetEquiv.symm x))) =
    cubeXor (tetraAlphabetEquiv (ci z)) x
  rw [map_mul, ci.apply_symm_apply]
  apply (Equiv.ofBijective fin8ToVec2
    ⟨Function.LeftInverse.injective vec2ToFin8_fin8ToVec2,
      Function.RightInverse.surjective fin8ToVec2_vec2ToFin8⟩).injective
  change fin8ToVec2 (vec2ToFin8 (Multiplicative.toAdd (ci z) + fin8ToVec2 x)) =
    fin8ToVec2 (cubeXor (vec2ToFin8 (Multiplicative.toAdd (ci z))) x)
  rw [fin8ToVec2_vec2ToFin8, fin8ToVec2_cubeXor, fin8ToVec2_vec2ToFin8]

/-- Canonical tree automorphism isomorphism `SphericalTreeAut tetraDiceRoll.alphabet k ≃*
TreeAut (Fin 8)` induced by `tetraLevelEquiv`. -/
noncomputable def tetraTreeAutEquiv (k : ℕ) :
    SphericalTreeAut tetraDiceRoll.alphabet k ≃* TreeAut (Fin 8) :=
  (SphericalTreeAut.congrMulEquiv tetraLevelEquiv k).trans
    (SphericalTreeAut.constMulEquiv (Fin 8) k)

private lemma firstLevelPerm_tetraTreeAutEquiv (k : ℕ)
    (g : SphericalTreeAut tetraDiceRoll.alphabet k) :
    (tetraTreeAutEquiv k g).firstLevelPerm = (tetraLevelEquiv k).permCongr g.firstLevelPerm := by
  change ((SphericalTreeAut.constMulEquiv (Fin 8) k)
    ((SphericalTreeAut.congrMulEquiv tetraLevelEquiv k) g)).firstLevelPerm = _
  rw [SphericalTreeAut.firstLevelPerm_constMulEquiv, SphericalTreeAut.firstLevelPerm_congrMulEquiv]

private lemma restrictLetter_tetraTreeAutEquiv (k : ℕ)
    (g : SphericalTreeAut tetraDiceRoll.alphabet k) (z : tetraDiceRoll.alphabet k) :
    (tetraTreeAutEquiv k g).restrictLetter (tetraLevelEquiv k z) =
      tetraTreeAutEquiv (k + 1) (g.restrictLetter z) := by
  change ((SphericalTreeAut.constMulEquiv (Fin 8) k)
    ((SphericalTreeAut.congrMulEquiv tetraLevelEquiv k) g)).restrictLetter
      (tetraLevelEquiv k z) =
    (SphericalTreeAut.constMulEquiv (Fin 8) (k + 1))
      ((SphericalTreeAut.congrMulEquiv tetraLevelEquiv (k + 1)) (g.restrictLetter z))
  rw [SphericalTreeAut.restrictLetter_constMulEquiv, SphericalTreeAut.restrictLetter_congrMulEquiv]

private lemma tetraLevelEquiv_cubeBasis (k : ℕ) (j : Fin 3) :
    tetraLevelEquiv k (cubeBasis (tetraDiceRoll.p k) (tetraDiceRoll.N k)
      (Fin.cast (tetraDiceRoll_N k).symm j)) =
      match j with | 0 => 1 | 1 => 2 | 2 => 4 := by
  change tetraAlphabetEquiv (diceCubeCast (tetraDiceRoll_p k) (tetraDiceRoll_N k) _) = _
  have hcast : Fin.cast (tetraDiceRoll_N k) (Fin.cast (tetraDiceRoll_N k).symm j) = j := rfl
  rw [diceCubeCast_cubeBasis, hcast]
  change vec2ToFin8 (Multiplicative.toAdd (cubeBasis 2 3 j)) = _
  rw [toAdd_cubeBasis]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl
  · have h : Pi.single (0 : Fin 3) (1 : ZMod 2) = ![1, 0, 0] := by
      ext i; fin_cases i <;> decide
    rw [h]; decide
  · have h : Pi.single (1 : Fin 3) (1 : ZMod 2) = ![0, 1, 0] := by
      ext i; fin_cases i <;> decide
    rw [h]; decide
  · have h : Pi.single (2 : Fin 3) (1 : ZMod 2) = ![0, 0, 1] := by
      ext i; fin_cases i <;> decide
    rw [h]; decide

private lemma tetraLevelEquiv_y (k : ℕ) (j : Fin 3) :
    tetraLevelEquiv k (tetraDiceRoll.y k (Fin.cast (tetraDiceRoll_N (k + 1)).symm j)) =
      match j with | 0 => 3 | 1 => 5 | 2 => 6 := by
  change tetraAlphabetEquiv (diceCubeCast (tetraDiceRoll_p k) (tetraDiceRoll_N k)
    (tetraDiceRoll.y k (Fin.cast (tetraDiceRoll_N (k + 1)).symm j))) = _
  rw [cast_tetraDiceRoll_y]; change vec2ToFin8 (tetraDefiningVec j) = _
  fin_cases j <;> decide

private lemma tetraTreeAutEquiv_basisAut (k : ℕ) (j : Fin 3) :
    tetraTreeAutEquiv k (tetraDiceRoll.basisAut k (Fin.cast (tetraDiceRoll_N k).symm j)) =
      match j with | 0 => tetraA | 1 => tetraB | 2 => tetraC := by
  have hb := tetraLevelEquiv_cubeBasis k j
  rcases j with ⟨_ | _ | _ | n, hn⟩
  · apply treeAut_ext_level1
    · ext x
      rw [firstLevelPerm_tetraTreeAutEquiv, DiceRoll.firstLevelPerm_basisAut, firstLevelPerm_tetraA,
        Equiv.permCongr_apply, Equiv.coe_mulLeft, aPerm_apply, tetraLevelEquiv_mul_symm]
      exact congrArg (fun t ↦ (cubeXor t x).val) hb
    · intro x; obtain ⟨y, rfl⟩ := (tetraLevelEquiv k).surjective x
      rw [restrictLetter_tetraTreeAutEquiv, DiceRoll.restrictLetter_basisAut, map_one,
        restrictLetter_tetraA]
  · apply treeAut_ext_level1
    · ext x
      rw [firstLevelPerm_tetraTreeAutEquiv, DiceRoll.firstLevelPerm_basisAut, firstLevelPerm_tetraB,
        Equiv.permCongr_apply, Equiv.coe_mulLeft, bPerm_apply, tetraLevelEquiv_mul_symm]
      exact congrArg (fun t ↦ (cubeXor t x).val) hb
    · intro x; obtain ⟨y, rfl⟩ := (tetraLevelEquiv k).surjective x
      rw [restrictLetter_tetraTreeAutEquiv, DiceRoll.restrictLetter_basisAut, map_one,
        restrictLetter_tetraB]
  · apply treeAut_ext_level1
    · ext x
      rw [firstLevelPerm_tetraTreeAutEquiv, DiceRoll.firstLevelPerm_basisAut, firstLevelPerm_tetraC,
        Equiv.permCongr_apply, Equiv.coe_mulLeft, cPerm_apply, tetraLevelEquiv_mul_symm]
      exact congrArg (fun t ↦ (cubeXor t x).val) hb
    · intro x; obtain ⟨y, rfl⟩ := (tetraLevelEquiv k).surjective x
      rw [restrictLetter_tetraTreeAutEquiv, DiceRoll.restrictLetter_basisAut, map_one,
        restrictLetter_tetraC]
  · omega

private lemma tetraOtherSection_eq_one (k : ℕ) (v : Fin 3 → ZMod 2) (x : Fin 8)
    (hx : x = vec2ToFin8 v) (hv0 : v ≠ 0) (hv : ∀ j3 : Fin 3, tetraDefiningVec j3 ≠ v) :
    (tetraTreeAutEquiv k (tetraDiceRoll.directedAut k)).restrictLetter x = 1 := by
  let ck := diceCubeCast (tetraDiceRoll_p k) (tetraDiceRoll_N k)
  let z : tetraDiceRoll.alphabet k := ck.symm (Multiplicative.ofAdd v)
  have hzx : x = tetraLevelEquiv k z := by
    change x = tetraAlphabetEquiv (ck (ck.symm (Multiplicative.ofAdd v)))
    rw [ck.apply_symm_apply]; exact hx
  have hne1 : z ≠ 1 := fun h1 ↦
    hv0 (congrArg Multiplicative.toAdd (ck.symm.injective (h1.trans (map_one _).symm)))
  have hnot : z ∉ tetraDiceRoll.definingSet k := fun hmem ↦ by
    rcases (DiceRoll.mem_definingSet_iff tetraDiceRoll k z).mp hmem with ⟨j, hj⟩
    apply hv (Fin.cast (tetraDiceRoll_N (k + 1)) j)
    have hcast := congrArg ck hj
    have hj_eq : j = Fin.cast (tetraDiceRoll_N (k + 1)).symm
        (Fin.cast (tetraDiceRoll_N (k + 1)) j) := rfl
    rw [hj_eq, cast_tetraDiceRoll_y, ck.apply_symm_apply] at hcast
    exact Multiplicative.ofAdd.injective hcast
  rw [hzx, restrictLetter_tetraTreeAutEquiv,
    tetraDiceRoll.restrictLetter_directedAut_other k hne1 hnot, map_one]

private lemma tetraTreeAutEquiv_directedAut (k : ℕ) :
    tetraTreeAutEquiv k (tetraDiceRoll.directedAut k) = tetraW := by
  suffices ∀ (n k : ℕ) (l : List (Fin 8)), l.length = n →
      tetraTreeAutEquiv k (tetraDiceRoll.directedAut k) l = tetraW l by
    ext1 l; exact this l.length k l rfl
  intro n; induction n with
  | zero => intro k l hl; rw [List.length_eq_zero_iff.mp hl]; simp
  | succ n ih =>
    intro k l hl; cases l with
    | nil => simp at hl
    | cons x w =>
      have hw : w.length = n := Nat.succ.inj hl
      rw [TreeAut.apply_cons, TreeAut.apply_cons]
      have hperm : (tetraTreeAutEquiv k (tetraDiceRoll.directedAut k)).firstLevelPerm = 1 := by
        rw [firstLevelPerm_tetraTreeAutEquiv, DiceRoll.firstLevelPerm_directedAut]
        ext z; simp [Equiv.permCongr_apply]
      rw [hperm, firstLevelPerm_tetraW, Equiv.Perm.one_apply]; congr 1
      have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
        fin_cases x <;> simp
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hz : (0 : Fin 8) = tetraLevelEquiv k 1 := by
          change (0 : Fin 8) = tetraAlphabetEquiv
            (diceCubeCast (tetraDiceRoll_p k) (tetraDiceRoll_N k) 1)
          rw [map_one]; change (0 : Fin 8) = vec2ToFin8 0; decide
        rw [restrictLetter_tetraW_zero, hz, restrictLetter_tetraTreeAutEquiv,
          DiceRoll.restrictLetter_directedAut_one]
        exact ih (k + 1) w hw
      · rw [restrictLetter_tetraW_one, tetraOtherSection_eq_one k ![1, 0, 0] 1 (by decide)
          (fun h ↦ by have := congrFun h 0; revert this; decide)
          (fun j h ↦ by fin_cases j <;> first
            | (have := congrFun h 0; revert this; decide)
            | (have := congrFun h 1; revert this; decide)
            | (have := congrFun h 2; revert this; decide))]
      · rw [restrictLetter_tetraW_two, tetraOtherSection_eq_one k ![0, 1, 0] 2 (by decide)
          (fun h ↦ by have := congrFun h 1; revert this; decide)
          (fun j h ↦ by fin_cases j <;> first
            | (have := congrFun h 0; revert this; decide)
            | (have := congrFun h 2; revert this; decide))]
      · have h3 : (3 : Fin 8) =
            tetraLevelEquiv k (tetraDiceRoll.y k (Fin.cast (tetraDiceRoll_N (k + 1)).symm 0)) :=
          (tetraLevelEquiv_y k 0).symm
        rw [restrictLetter_tetraW_three, h3, restrictLetter_tetraTreeAutEquiv,
          DiceRoll.restrictLetter_directedAut_y, tetraTreeAutEquiv_basisAut (k + 1) 0]
      · rw [restrictLetter_tetraW_four, tetraOtherSection_eq_one k ![0, 0, 1] 4 (by decide)
          (fun h ↦ by have := congrFun h 2; revert this; decide)
          (fun j h ↦ by fin_cases j <;> first
            | (have := congrFun h 0; revert this; decide)
            | (have := congrFun h 1; revert this; decide))]
      · have h5 : (5 : Fin 8) =
            tetraLevelEquiv k (tetraDiceRoll.y k (Fin.cast (tetraDiceRoll_N (k + 1)).symm 1)) :=
          (tetraLevelEquiv_y k 1).symm
        rw [restrictLetter_tetraW_five, h5, restrictLetter_tetraTreeAutEquiv,
          DiceRoll.restrictLetter_directedAut_y, tetraTreeAutEquiv_basisAut (k + 1) 1]
      · have h6 : (6 : Fin 8) =
            tetraLevelEquiv k (tetraDiceRoll.y k (Fin.cast (tetraDiceRoll_N (k + 1)).symm 2)) :=
          (tetraLevelEquiv_y k 2).symm
        rw [restrictLetter_tetraW_six, h6, restrictLetter_tetraTreeAutEquiv,
          DiceRoll.restrictLetter_directedAut_y, tetraTreeAutEquiv_basisAut (k + 1) 2]
      · rw [restrictLetter_tetraW_seven, tetraOtherSection_eq_one k ![1, 1, 1] 7 (by decide)
          (fun h ↦ by have := congrFun h 0; revert this; decide)
          (fun j h ↦ by fin_cases j <;> first
            | (have := congrFun h 0; revert this; decide)
            | (have := congrFun h 1; revert this; decide)
            | (have := congrFun h 2; revert this; decide))]

theorem map_tetraTreeAutEquiv_tetraDiceGroup :
    tetraDiceRoll.group.map (tetraTreeAutEquiv 0).toMonoidHom = tetraGroup := by
  rw [DiceRoll.group_def, DiceRoll.groupAt_def, tetraGroup_def, MonoidHom.map_closure]
  congr 1; ext g
  simp only [Set.mem_image, Set.mem_insert_iff, DiceRoll.mem_basisAutSet_iff,
    MulEquiv.coe_toMonoidHom, Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, rfl | ⟨j, rfl⟩, rfl⟩
    · left; exact tetraTreeAutEquiv_directedAut 0
    · set j3 : Fin 3 := Fin.cast (tetraDiceRoll_N 0) j
      have hj : j = Fin.cast (tetraDiceRoll_N 0).symm j3 := rfl
      rw [hj, tetraTreeAutEquiv_basisAut 0 j3]
      rcases j3 with ⟨_ | _ | _ | n, hn⟩ <;> [simp; simp; simp; omega]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨tetraDiceRoll.directedAut 0, Or.inl rfl, tetraTreeAutEquiv_directedAut 0⟩
    · exact ⟨_, Or.inr ⟨_, rfl⟩, tetraTreeAutEquiv_basisAut 0 0⟩
    · exact ⟨_, Or.inr ⟨_, rfl⟩, tetraTreeAutEquiv_basisAut 0 1⟩
    · exact ⟨_, Or.inr ⟨_, rfl⟩, tetraTreeAutEquiv_basisAut 0 2⟩

/-- Explicit group isomorphism between the dice group of `tetraDiceRoll` and the tetrahedron group
`tetraGroup`. -/
noncomputable def tetraDiceGroup_mulEquiv_tetraGroup :
    tetraDiceRoll.group ≃* tetraGroup :=
  (Subgroup.equivMapOfInjective tetraDiceRoll.group (tetraTreeAutEquiv 0).toMonoidHom
    (tetraTreeAutEquiv 0).injective).trans
    (MulEquiv.subgroupCongr map_tetraTreeAutEquiv_tetraDiceGroup)

/-! ### 5. Concrete Witnesses and Boundary Obstructions -/

private lemma nat_prime_three : Nat.Prime 3 := by decide

private def c3SqVec : Fin 2 → Fin 2 → ZMod 3
  | 0 => ![1, 1]
  | 1 => ![1, 2]

private lemma c3SqVec_ne_zero (j : Fin 2) : c3SqVec j ≠ 0 := fun h ↦ by
  have := congrFun h 0; fin_cases j <;> revert this <;> decide

private lemma c3SqVec_injective : Function.Injective c3SqVec := fun j₁ j₂ h ↦ by
  fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | (have := congrFun h 1; revert this; decide)

private lemma c3SqVec_line (j₁ j₂ : Fin 2) (c : Fin 3) (hc : (c : ℕ) ≠ 0)
    (hmul : (c : ℕ) • c3SqVec j₁ = c3SqVec j₂) : j₁ = j₂ := by
  fin_cases c
  · exact absurd rfl hc
  · fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | (have h := congrFun hmul 1; revert h; decide)
  · fin_cases j₁ <;> fin_cases j₂ <;> (have h := congrFun hmul 0; revert h; decide)

/-- Constant-cube dice roll with $H_i = \mathbf{C}_3^2$ and defining points `(1, 1)` and `(1, 2)`,
satisfying `IsPeriodic 1` and `IsLuckyDDMin` at every step. -/
def c3SqDiceRoll : DiceRoll where
  p _ := 3
  N _ := 2
  prime_p _ := nat_prime_three
  pos_N _ := by decide
  y _ j := Multiplicative.ofAdd (c3SqVec j)
  y_ne_one _ j h := c3SqVec_ne_zero j (congrArg Multiplicative.toAdd h)
  y_injective _ _ _ h := c3SqVec_injective (congrArg Multiplicative.toAdd h)

@[simp] theorem c3SqDiceRoll_p (i : ℕ) : c3SqDiceRoll.p i = 3 := by rfl
@[simp] theorem c3SqDiceRoll_N (i : ℕ) : c3SqDiceRoll.N i = 2 := by rfl

theorem c3SqDiceRoll_y_const (i : ℕ) (j : Fin (c3SqDiceRoll.N 0)) :
    diceCubeCast (c3SqDiceRoll_p i |>.trans (c3SqDiceRoll_p 0).symm)
      (c3SqDiceRoll_N i |>.trans (c3SqDiceRoll_N 0).symm)
      (c3SqDiceRoll.y i
        (Fin.cast (c3SqDiceRoll_N (i + 1) |>.trans (c3SqDiceRoll_N 0).symm).symm j)) =
      c3SqDiceRoll.y 0
        (Fin.cast (c3SqDiceRoll_N 1 |>.trans (c3SqDiceRoll_N 0).symm).symm j) := by
  rfl

theorem isPeriodic_c3SqDiceRoll : c3SqDiceRoll.IsPeriodic 1 :=
  ⟨by decide, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- `c3SqDiceRoll` satisfies `IsLuckyDDMin` at every step `i`. -/
theorem isLuckyDDMin_c3SqDiceRoll (i : ℕ) : IsLuckyDDMin c3SqDiceRoll i := by
  refine isLuckyDDMin_of_cast 3 2 3 2 2 (c3SqDiceRoll_p i) (c3SqDiceRoll_N i)
    (c3SqDiceRoll_p (i + 1)) (c3SqDiceRoll_N (i + 1)) (c3SqDiceRoll_N (i + 2))
    c3SqVec (fun _ ↦ rfl) c3SqVec (fun _ ↦ rfl) c3SqVec_line fun j m ↦ ?_
  fin_cases j <;> fin_cases m <;>
    first | exact ⟨1, by decide, by decide⟩ | exact ⟨0, by decide, by decide⟩

private def oscDim : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | n + 3 => oscDim n

private lemma oscDim_add_three (i : ℕ) : oscDim (i + 3) = oscDim i := rfl

private lemma oscDim_pos : ∀ i : ℕ, 0 < oscDim i
  | 0 | 1 | 2 => by decide
  | i + 3 => oscDim_pos i

private def oscVec0 : Fin 2 → Fin 1 → ZMod 3
  | 0 => ![1]
  | 1 => ![2]

private lemma oscVec0_ne_zero (j : Fin 2) : oscVec0 j ≠ 0 := fun h ↦ by
  have := congrFun h 0; fin_cases j <;> revert this <;> decide

private lemma oscVec0_injective : Function.Injective oscVec0 := fun j₁ j₂ h ↦ by
  fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | (have := congrFun h 0; revert this; decide)

private def oscDefining : ∀ i : ℕ, Fin (oscDim (i + 1)) → DiceCube 3 (oscDim i)
  | 0 => fun j ↦ Multiplicative.ofAdd (oscVec0 j)
  | 1 => fun j ↦ Multiplicative.ofAdd (c3SqVec j)
  | 2 => fun _ ↦ Multiplicative.ofAdd ![1, 1]
  | n + 3 => oscDefining n

/-- A `3`-periodic dice roll over $p = 3$ with oscillating cube dimensions
$N = (1, 2, 2, 1, 2, 2, \dots)$ starting with $H_0 = \mathbf{C}_3$,
$w_0 = (w_1|_{1}, a_{1,0}|_a, a_{1,1}|_{a^2})$, and $H_1 = \mathbf{C}_3^2$, achieving
`IsLuckyDDMin` at step `1` (and every step `3k + 1`). -/
def oscillatingC3DiceRoll : DiceRoll where
  p _ := 3
  N := oscDim
  prime_p _ := nat_prime_three
  pos_N := oscDim_pos
  y := oscDefining
  y_ne_one := by
    intro i; induction i using oscDim.induct with
    | case1 => exact fun j h ↦ oscVec0_ne_zero j (congrArg Multiplicative.toAdd h)
    | case2 => exact fun j h ↦ c3SqVec_ne_zero j (congrArg Multiplicative.toAdd h)
    | case3 =>
      intro _ h
      have h0 : (![1, 1] : Fin 2 → ZMod 3) = 0 := congrArg Multiplicative.toAdd h
      have := congrFun h0 0; revert this; decide
    | case4 _ ih => exact ih
  y_injective := by
    intro i; induction i using oscDim.induct with
    | case1 => exact fun _ _ h ↦ oscVec0_injective (congrArg Multiplicative.toAdd h)
    | case2 => exact fun _ _ h ↦ c3SqVec_injective (congrArg Multiplicative.toAdd h)
    | case3 =>
      intro j₁ j₂ _
      have h1 : j₁.val < 1 := j₁.isLt; have h2 : j₂.val < 1 := j₂.isLt
      exact Fin.ext (by omega)
    | case4 _ ih => exact ih

@[simp] theorem oscillatingC3DiceRoll_p (i : ℕ) : oscillatingC3DiceRoll.p i = 3 := by rfl
theorem oscillatingC3DiceRoll_N_zero : oscillatingC3DiceRoll.N 0 = 1 := by rfl
theorem oscillatingC3DiceRoll_N_one : oscillatingC3DiceRoll.N 1 = 2 := by rfl
theorem oscillatingC3DiceRoll_N_two : oscillatingC3DiceRoll.N 2 = 2 := by rfl

theorem isPeriodic_oscillatingC3DiceRoll : oscillatingC3DiceRoll.IsPeriodic 3 :=
  ⟨by decide, fun _ ↦ rfl, oscDim_add_three, fun _ _ ↦ rfl⟩

theorem isLuckyDDMin_oscillatingC3DiceRoll_one : IsLuckyDDMin oscillatingC3DiceRoll 1 := by
  let v₂ : Fin 1 → Fin 2 → ZMod 3 := fun _ ↦ ![1, 1]
  refine isLuckyDDMin_of_cast 3 2 3 2 1 (rfl : oscillatingC3DiceRoll.p 1 = 3)
    oscillatingC3DiceRoll_N_one (rfl : oscillatingC3DiceRoll.p 2 = 3)
    oscillatingC3DiceRoll_N_two (rfl : oscillatingC3DiceRoll.N 3 = 1)
    c3SqVec (fun _ ↦ rfl) v₂ (fun _ ↦ rfl) c3SqVec_line fun j m ↦ ?_
  fin_cases j <;> fin_cases m
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩

theorem isLuckyD_oscillatingC3DiceRoll_one : IsLuckyD oscillatingC3DiceRoll 1 :=
  isLuckyDDMin_oscillatingC3DiceRoll_one.isLuckyD

private def altPrime23 : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | n + 2 => altPrime23 n

private def altDim32 : ℕ → ℕ
  | 0 => 3
  | 1 => 2
  | n + 2 => altDim32 n

private lemma altPrime23_add_two (i : ℕ) : altPrime23 (i + 2) = altPrime23 i := rfl
private lemma altDim32_add_two (i : ℕ) : altDim32 (i + 2) = altDim32 i := rfl

private lemma altPrime23_prime : ∀ i : ℕ, (altPrime23 i).Prime
  | 0 => Nat.prime_two
  | 1 => nat_prime_three
  | i + 2 => altPrime23_prime i

private lemma altDim32_pos : ∀ i : ℕ, 0 < altDim32 i
  | 0 | 1 => by decide
  | i + 2 => altDim32_pos i

private def mpEvenVec : Fin 2 → Fin 3 → ZMod 2
  | 0 => ![1, 1, 0]
  | 1 => ![1, 0, 1]

private def mpOddVec : Fin 3 → Fin 2 → ZMod 3
  | 0 => ![1, 1]
  | 1 => ![1, 2]
  | 2 => ![2, 1]

private lemma mpEvenVec_ne_zero (j : Fin 2) : mpEvenVec j ≠ 0 := fun h ↦ by
  have := congrFun h 0; fin_cases j <;> revert this <;> decide

private lemma mpOddVec_ne_zero (j : Fin 3) : mpOddVec j ≠ 0 := fun h ↦ by
  have := congrFun h 0; fin_cases j <;> revert this <;> decide

private lemma mpEvenVec_injective : Function.Injective mpEvenVec := fun j₁ j₂ h ↦ by
  fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | (have := congrFun h 1; revert this; decide)

private lemma mpOddVec_injective : Function.Injective mpOddVec := fun j₁ j₂ h ↦ by
  fin_cases j₁ <;> fin_cases j₂ <;> first
    | rfl
    | (have := congrFun h 0; revert this; decide)
    | (have := congrFun h 1; revert this; decide)

private def multiPrimeDefining :
    ∀ i : ℕ, Fin (altDim32 (i + 1)) → DiceCube (altPrime23 i) (altDim32 i)
  | 0 => fun j ↦ Multiplicative.ofAdd (mpEvenVec j)
  | 1 => fun j ↦ Multiplicative.ofAdd (mpOddVec j)
  | n + 2 => multiPrimeDefining n

/-- A `2`-periodic multi-prime dice roll alternating between $H_{2k} = \mathbf{C}_2^3$ and
$H_{2k+1} = \mathbf{C}_3^2$ (prime set $P = \{2, 3\}$), satisfying `IsLuckyDDMin` at all even
steps. -/
def multiPrime23DiceRoll : DiceRoll where
  p := altPrime23
  N := altDim32
  prime_p := altPrime23_prime
  pos_N := altDim32_pos
  y := multiPrimeDefining
  y_ne_one := by
    intro i; induction i using altPrime23.induct with
    | case1 => exact fun j h ↦ mpEvenVec_ne_zero j (congrArg Multiplicative.toAdd h)
    | case2 => exact fun j h ↦ mpOddVec_ne_zero j (congrArg Multiplicative.toAdd h)
    | case3 _ ih => exact ih
  y_injective := by
    intro i; induction i using altPrime23.induct with
    | case1 => exact fun _ _ h ↦ mpEvenVec_injective (congrArg Multiplicative.toAdd h)
    | case2 => exact fun _ _ h ↦ mpOddVec_injective (congrArg Multiplicative.toAdd h)
    | case3 _ ih => exact ih

theorem multiPrime23DiceRoll_p_zero : multiPrime23DiceRoll.p 0 = 2 := by rfl
theorem multiPrime23DiceRoll_p_one : multiPrime23DiceRoll.p 1 = 3 := by rfl

theorem isPeriodic_multiPrime23DiceRoll : multiPrime23DiceRoll.IsPeriodic 2 :=
  ⟨by decide, altPrime23_add_two, altDim32_add_two, fun _ _ ↦ rfl⟩

theorem isLuckyDDMin_multiPrime23DiceRoll_zero : IsLuckyDDMin multiPrime23DiceRoll 0 := by
  refine isLuckyDDMin_of_cast 2 3 3 2 3 (rfl : multiPrime23DiceRoll.p 0 = 2)
    (rfl : multiPrime23DiceRoll.N 0 = 3) (rfl : multiPrime23DiceRoll.p 1 = 3)
    (rfl : multiPrime23DiceRoll.N 1 = 2) (rfl : multiPrime23DiceRoll.N 2 = 3)
    mpEvenVec (fun _ ↦ rfl) mpOddVec (fun _ ↦ rfl) ?_ ?_
  · intro j₁ j₂ c hc hmul
    fin_cases c
    · exact absurd rfl hc
    · fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | (have h := congrFun hmul 1; revert h; decide)
  · intro j m
    fin_cases j <;> fin_cases m <;>
      first | exact ⟨1, by decide, by decide⟩ | exact ⟨0, by decide, by decide⟩

theorem isLuckyD_multiPrime23DiceRoll_zero : IsLuckyD multiPrime23DiceRoll 0 :=
  isLuckyDDMin_multiPrime23DiceRoll_zero.isLuckyD

/-! #### Sharp Obstruction Theorems and Counterexample for $\mathbf{C}_2$ and $\mathbf{C}_2^2$ -/

private lemma nextFace_top (R : DiceRoll) (m : ℕ) : R.nextFace m ⊤ = ⊤ := by
  classical
  rw [R.nextFace_eq_coordFace m ⊤]
  have hfilt : (Finset.univ.filter fun j : Fin (R.N (m + 1)) ↦ R.y m j ∈ (⊤ : Subgroup _)) =
      Finset.univ := by ext j; simp
  rw [hfilt, coordFace_univ]

private lemma faceSeq_eq_top_of_zero_eq_top (R : DiceRoll) (i : ℕ)
    {F₀ : Subgroup (R.alphabet i)} (hF₀ : F₀ = ⊤) :
    ∀ k : ℕ, R.faceSeq i F₀ k = ⊤
  | 0 => by rw [DiceRoll.faceSeq_zero]; exact hF₀
  | k + 1 => by
    rw [DiceRoll.faceSeq_succ, faceSeq_eq_top_of_zero_eq_top R i hF₀ k, nextFace_top]

/-- If $H_i = \mathbf{C}_2$ (`R.p i = 2` and `R.N i = 1`), then a lucky dice roll at step `i` is
impossible (`¬ IsLuckyD R i`), because the unique non-trivial line equals the entire cube $H_i$,
forcing every subsequent coordinate face $\Pi_{i+k}$ to equal $H_{i+k}$. -/
theorem not_isLuckyD_of_p_eq_two_of_N_eq_one (R : DiceRoll) (i : ℕ)
    (hp : R.p i = 2) (hN : R.N i = 1) : ¬ IsLuckyD R i := by
  intro hlucky
  have : Finite (R.alphabet i) := R.finite_alphabet i
  let h : R.alphabet i := cubeBasis (R.p i) (R.N i) ⟨0, hN ▸ Nat.zero_lt_one⟩
  have hh : h ≠ 1 := cubeBasis_ne_one (R.prime_p i) _
  have htop : cubeLine (R.p i) (R.N i) h = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [natCard_cubeLine (R.prime_p i) hh, natCard_diceCube (R.prime_p i), hp, hN, pow_one]
  obtain ⟨k, hk⟩ := (isLuckyD_iff R i).mp hlucky h hh
  have hfk : R.faceSeq i (cubeLine (R.p i) (R.N i) h) k = ⊤ :=
    faceSeq_eq_top_of_zero_eq_top R i htop k
  rw [DiceRoll.definingInFace_def, hfk] at hk
  obtain ⟨y₀, hy₀⟩ := R.definingSet_nonempty (i + k)
  have hmem : y₀ ∈ R.definingSet (i + k) ∩ ((⊤ : Subgroup (R.alphabet (i + k))) : Set _) :=
    ⟨hy₀, trivial⟩
  rw [hk] at hmem; exact hmem

private lemma zmod2_eq_zero_or_one (v : ZMod 2) : v = 0 ∨ v = 1 := by
  fin_cases v <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma c2Sq_coord_eq_one {p n : ℕ} (hp : p = 2) (hN : n = 2)
    (z : DiceCube p n) (b : Fin n) (hval : Multiplicative.toAdd z b ≠ 0) :
    Multiplicative.toAdd (diceCubeCast hp hN z) (Fin.cast hN b) = 1 := by
  subst hp; subst hN; rw [diceCubeCast_self, Fin.cast_eq_self]
  exact (zmod2_eq_zero_or_one _).resolve_left hval

/-- When $H_{i+1} = \mathbf{C}_2^2$ (`R.p (i + 1) = 2` and `R.N (i + 1) = 2`) and
$N_{i+2} \ge 2$ (for example whenever rank-$1$ cubes such as $H_{i+2} = \mathbf{C}_2$ are
avoided), condition `IsLuckyDD R i` cannot hold, because at least one of the $\ge 2$ distinct
non-identity points of $Y_{i+1} \subset \mathbf{C}_2^2 \setminus \{1\}$ must lie on one of the two
coordinate axes of $\mathbf{C}_2^2$. -/
theorem not_isLuckyDD_of_c2Sq_of_two_le_N (R : DiceRoll) (i : ℕ)
    (hp : R.p (i + 1) = 2) (hN : R.N (i + 1) = 2) (hN2 : 2 ≤ R.N (i + 2)) :
    ¬ IsLuckyDD R i := by
  intro hDD
  let c1 := diceCubeCast hp hN
  have h0_lt : 0 < R.N (i + 1 + 1) := by change 0 < R.N (i + 2); omega
  have h1_lt : 1 < R.N (i + 1 + 1) := by change 1 < R.N (i + 2); omega
  let y₀ := R.y (i + 1) ⟨0, h0_lt⟩
  let y₁ := R.y (i + 1) ⟨1, h1_lt⟩
  have hy_ne : y₀ ≠ y₁ := fun heq ↦ Nat.zero_ne_one (congrArg Fin.val (R.y_injective (i + 1) heq))
  have havoid : ∀ m : Fin (R.N (i + 1 + 1)), ∀ j : Fin 2,
      Multiplicative.toAdd (c1 (R.y (i + 1) m)) j = 1 := by
    intro m j
    let j' : Fin (R.N (i + 1)) := Fin.cast hN.symm (1 - j)
    let hline_pt : R.alphabet i := R.y i j'
    have hempty := (isLuckyDD_iff R i).mp hDD hline_pt (R.y_ne_one i j')
    have hnot : R.y (i + 1) m ∉ R.faceSeq i (cubeLine (R.p i) (R.N i) hline_pt) 1 := by
      intro hmem
      have hinter : R.y (i + 1) m ∈ R.definingInFace i (cubeLine (R.p i) (R.N i) hline_pt) 1 := by
        rw [DiceRoll.definingInFace_def]; exact ⟨R.y_mem_definingSet (i + 1) m, hmem⟩
      rw [hempty] at hinter; exact hinter
    rw [DiceRoll.faceSeq_succ, DiceRoll.faceSeq_zero] at hnot
    have hsub : coordFace (R.p (i + 1)) (R.N (i + 1)) {j'} ≤
        R.nextFace i (cubeLine (R.p i) (R.N i) hline_pt) := by
      rw [coordFace_def, Subgroup.closure_le]
      rintro _ ⟨a, ha, rfl⟩
      rw [Finset.mem_coe, Finset.mem_singleton] at ha; subst ha
      exact R.mem_nextFace_of_y_mem i (self_mem_cubeLine _ _ _)
    have hnot_axis : R.y (i + 1) m ∉ coordFace (R.p (i + 1)) (R.N (i + 1)) {j'} :=
      fun hm ↦ hnot (hsub hm)
    rw [mem_coordFace_iff] at hnot_axis; push Not at hnot_axis
    rcases hnot_axis with ⟨b, hb, hval⟩; rw [Finset.mem_singleton] at hb
    have hbj : Fin.cast hN b = j := by
      have hb' : Fin.cast hN b ≠ 1 - j := fun heq ↦
        hb (Fin.cast_injective hN (by simpa [j'] using heq))
      set u := Fin.cast hN b; clear_value u
      fin_cases j <;> fin_cases u <;> first | rfl | exact absurd rfl hb'
    rw [← hbj]; exact c2Sq_coord_eq_one hp hN (R.y (i + 1) m) b hval
  have heq_c1 : c1 y₀ = c1 y₁ := by
    apply Multiplicative.toAdd.injective; ext j
    rw [havoid ⟨0, h0_lt⟩ j, havoid ⟨1, h1_lt⟩ j]
  exact hy_ne (c1.injective heq_c1)

private def c2SqCounterPrime : ℕ → ℕ
  | 1 => 2
  | _ => 3

private def c2SqCounterDim : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | _ + 2 => 1

private lemma c2SqCounterPrime_prime : ∀ i : ℕ, (c2SqCounterPrime i).Prime
  | 0 => nat_prime_three
  | 1 => Nat.prime_two
  | _ + 2 => nat_prime_three

private lemma c2SqCounterDim_pos : ∀ i : ℕ, 0 < c2SqCounterDim i
  | 0 | 1 => by decide
  | _ + 2 => Nat.zero_lt_one

private def c2SqCounterVec0 : Fin 2 → Fin 2 → ZMod 3
  | 0 => ![1, 0]
  | 1 => ![0, 1]

private lemma c2SqCounterVec0_ne_zero (j : Fin 2) : c2SqCounterVec0 j ≠ 0 := fun h ↦ by
  fin_cases j <;> [have := congrFun h 0; have := congrFun h 1] <;> revert this <;> decide

private lemma c2SqCounterVec0_injective : Function.Injective c2SqCounterVec0 := fun j₁ j₂ h ↦ by
  fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | (have := congrFun h 0; revert this; decide)

private def c2SqCounterDefining :
    ∀ i : ℕ, Fin (c2SqCounterDim (i + 1)) → DiceCube (c2SqCounterPrime i) (c2SqCounterDim i)
  | 0 => fun j ↦ Multiplicative.ofAdd (c2SqCounterVec0 j)
  | 1 => fun _ ↦ Multiplicative.ofAdd ![1, 1]
  | _ + 2 => fun _ ↦ Multiplicative.ofAdd ![1]

/-- A valid dice roll with $H_0 = \mathbf{C}_3^2$, $H_1 = \mathbf{C}_2^2$, and
$H_k = \mathbf{C}_3$ for $k \ge 2$ (`N 2 = 1`), demonstrating that `IsLuckyDDMin` (and hence
`IsLuckyD`) can still hold at step `0` when $H_1 = \mathbf{C}_2^2$ if `N 2 = 1`. -/
def c2SqLuckyCounterexample : DiceRoll where
  p := c2SqCounterPrime
  N := c2SqCounterDim
  prime_p := c2SqCounterPrime_prime
  pos_N := c2SqCounterDim_pos
  y := c2SqCounterDefining
  y_ne_one
    | 0, j => fun h ↦ c2SqCounterVec0_ne_zero j (congrArg Multiplicative.toAdd h)
    | 1, _ => fun h ↦ by
      have h0 : (![1, 1] : Fin 2 → ZMod 2) = 0 := congrArg Multiplicative.toAdd h
      have := congrFun h0 0; revert this; decide
    | _ + 2, _ => fun h ↦ by
      have h0 : (![1] : Fin 1 → ZMod 3) = 0 := congrArg Multiplicative.toAdd h
      have := congrFun h0 0; revert this; decide
  y_injective
    | 0, _, _, h => c2SqCounterVec0_injective (congrArg Multiplicative.toAdd h)
    | 1, j₁, j₂, _ => by
      have h1 : j₁.val < 1 := j₁.isLt; have h2 : j₂.val < 1 := j₂.isLt; exact Fin.ext (by omega)
    | _ + 2, j₁, j₂, _ => by
      have h1 : j₁.val < 1 := j₁.isLt; have h2 : j₂.val < 1 := j₂.isLt; exact Fin.ext (by omega)

/-- Specification of `c2SqLuckyCounterexample`: $H_1 = \mathbf{C}_2^2$, yet both `IsLuckyDDMin`
and `IsLuckyD` hold at step `0` (with $N_2 = 1$). -/
theorem c2SqLuckyCounterexample_spec :
    c2SqLuckyCounterexample.p 1 = 2 ∧
    c2SqLuckyCounterexample.N 1 = 2 ∧
    IsLuckyDDMin c2SqLuckyCounterexample 0 ∧
    IsLuckyD c2SqLuckyCounterexample 0 := by
  have hmin : IsLuckyDDMin c2SqLuckyCounterexample 0 := by
    let v₁ : Fin 1 → Fin 2 → ZMod 2 := fun _ ↦ ![1, 1]
    refine isLuckyDDMin_of_cast 3 2 2 2 1 (rfl : c2SqLuckyCounterexample.p 0 = 3)
      (rfl : c2SqLuckyCounterexample.N 0 = 2) (rfl : c2SqLuckyCounterexample.p 1 = 2)
      (rfl : c2SqLuckyCounterexample.N 1 = 2) (rfl : c2SqLuckyCounterexample.N 2 = 1)
      c2SqCounterVec0 (fun _ ↦ rfl) v₁ (fun _ ↦ rfl) ?_ ?_
    · intro j₁ j₂ c hc hmul
      fin_cases c
      · exact absurd rfl hc
      · fin_cases j₁ <;> fin_cases j₂ <;> first
          | rfl
          | (have h := congrFun hmul 0; revert h; decide)
      · fin_cases j₁ <;> fin_cases j₂ <;>
          (have h := congrFun hmul 0; revert h; decide)
    · intro j m
      fin_cases j <;> fin_cases m
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
  exact ⟨rfl, rfl, hmin, hmin.isLuckyD⟩

end Papers.arxiv_2504_00838
