module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Petrogradsky, "Dice periodic
   groups", arXiv:2504.00838, https://arxiv.org/abs/2504.00838. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GroupAction.RootedTree.SphericallyHomogeneous
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Dice Groups: Definitions, Directed Automorphisms, and Lucky Roll Conditions

This module formalizes the general construction of dice groups acting on spherically homogeneous
rooted trees and the hierarchy of lucky dice roll conditions at each level. Levels are 0-indexed
in Lean (so level `i : ℕ` corresponds to index $i + 1$ in the source paper).

## Main declarations

* `Papers.arxiv_2504_00838.DiceCube`, `cubeBasis`, `cubeBasisSet`, `coordFace`, `cubeLine`:
  elementary abelian cubes $H_i = \mathbf{C}_{p_i}^{N_i}$, their standard bases $A_i$,
  coordinate faces through $1_i$, and lines $\langle h \rangle$ through $1_i$.
* `Papers.arxiv_2504_00838.DiceRoll`: the branching data $(p_i, N_i, Y_i)_{i \ge 0}$ specifying
  a sequence of elementary abelian cubes and injective nonidentity defining points
  $Y_i = \{y_{i, j} \mid 0 \le j < N_{i+1}\} \subset H_i \setminus \{1_i\}$.
* `DiceRoll.rootedHom`, `DiceRoll.basisAut`, `DiceRoll.directedAut`, `DiceRoll.wConj`:
  the rooted cube action $H_i \hookrightarrow \mathrm{Aut}\,T_{\langle i \rangle}$, the directed
  automorphisms $w_i$, and their conjugates $v_\alpha = \alpha^{-1} w_i \alpha$.
* `DiceRoll.groupAt`, `DiceRoll.group`: the dice groups $G_i = \langle w_i, A_i \rangle$ and
  $G = G_0$, together with order relations $a_{ij}^{p_i} = 1$ and $w_i^q = 1$.
* `DiceRoll.nextFace`, `DiceRoll.faceSeq`, `DiceRoll.definingInFace`, `DiceRoll.maxLineHits`,
  `IsLuckyD`, `IsLuckyDD`, `IsLuckyDDMax`, `IsLuckyDDMax1`, `IsLuckyDDMin`:
  the recursive face sequence and the five lucky dice roll conditions with their complete
  implication chain.

## Source correspondence

Formalizes Subsections 3.2 and 3.3 (`dice-3.tex`, arXiv:2504.00838,
equations `\eqref{Yi}`, `\eqref{wi}`, `\eqref{qqq}`, `\eqref{line}`, `\eqref{section}`), under
standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00838

open TreeAut

/-! ### Elementary Abelian Cubes, Coordinate Faces, and Lines -/

/-- The elementary abelian cube $\mathbf{C}_p^n$ realized multiplicatively as
`Multiplicative (Fin n → ZMod p)`. -/
abbrev DiceCube (p n : ℕ) : Type := Multiplicative (Fin n → ZMod p)

/-- The `j`-th standard basis element of `DiceCube p n`. -/
def cubeBasis (p n : ℕ) (j : Fin n) : DiceCube p n :=
  Multiplicative.ofAdd (Pi.single j (1 : ZMod p))

theorem cubeBasis_def (p n : ℕ) (j : Fin n) :
    cubeBasis p n j = Multiplicative.ofAdd (Pi.single j (1 : ZMod p)) := by rfl
@[simp] theorem toAdd_cubeBasis (p n : ℕ) (j : Fin n) :
    Multiplicative.toAdd (cubeBasis p n j) = Pi.single j (1 : ZMod p) := by rfl

/-- The standard basis set of `DiceCube p n`. -/
def cubeBasisSet (p n : ℕ) : Set (DiceCube p n) := Set.range (cubeBasis p n)

theorem cubeBasisSet_def (p n : ℕ) : cubeBasisSet p n = Set.range (cubeBasis p n) := by rfl
@[simp] theorem mem_cubeBasisSet_iff (p n : ℕ) (h : DiceCube p n) :
    h ∈ cubeBasisSet p n ↔ ∃ j : Fin n, cubeBasis p n j = h := by rfl
theorem cubeBasis_mem_cubeBasisSet (p n : ℕ) (j : Fin n) :
    cubeBasis p n j ∈ cubeBasisSet p n := ⟨j, rfl⟩

theorem diceCube_pow_eq_one {p n : ℕ} (h : DiceCube p n) : h ^ p = 1 := by
  apply Multiplicative.toAdd.injective; ext j; simp [nsmul_eq_mul]
theorem cubeBasis_pow_eq_one {p n : ℕ} (j : Fin n) : cubeBasis p n j ^ p = 1 :=
  diceCube_pow_eq_one (cubeBasis p n j)

theorem cubeBasis_ne_one {p n : ℕ} (hp : p.Prime) (j : Fin n) : cubeBasis p n j ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  intro h; have hj := congrFun (congrArg Multiplicative.toAdd h) j; simp at hj

theorem cubeBasis_injective {p n : ℕ} (hp : p.Prime) : Function.Injective (cubeBasis p n) := by
  have : Fact p.Prime := ⟨hp⟩
  intro j₁ j₂ h; by_contra hne
  have hj := congrFun (congrArg Multiplicative.toAdd h) j₁; simp [Pi.single_eq_of_ne hne] at hj

theorem orderOf_diceCube_of_ne_one {p n : ℕ} (hp : p.Prime) {h : DiceCube p n} (hh : h ≠ 1) :
    orderOf h = p := by
  have : Fact p.Prime := ⟨hp⟩; exact orderOf_eq_prime (diceCube_pow_eq_one h) hh

theorem orderOf_cubeBasis {p n : ℕ} (hp : p.Prime) (j : Fin n) : orderOf (cubeBasis p n j) = p :=
  orderOf_diceCube_of_ne_one hp (cubeBasis_ne_one hp j)

theorem natCard_diceCube {p n : ℕ} (hp : p.Prime) : Nat.card (DiceCube p n) = p ^ n := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card]; simp [ZMod.card]

theorem nontrivial_diceCube {p n : ℕ} (hp : p.Prime) (hn : 0 < n) : Nontrivial (DiceCube p n) :=
  ⟨⟨cubeBasis p n ⟨0, hn⟩, 1, cubeBasis_ne_one hp ⟨0, hn⟩⟩⟩

/-- Coordinate face of `DiceCube p n` passing through `1` spanned by `J : Finset (Fin n)`. -/
def coordFace (p n : ℕ) (J : Finset (Fin n)) : Subgroup (DiceCube p n) :=
  Subgroup.closure (cubeBasis p n '' (J : Set (Fin n)))

theorem coordFace_def (p n : ℕ) (J : Finset (Fin n)) :
    coordFace p n J = Subgroup.closure (cubeBasis p n '' (J : Set (Fin n))) := by rfl

theorem mem_coordFace_iff (p n : ℕ) (J : Finset (Fin n)) (h : DiceCube p n) :
    h ∈ coordFace p n J ↔ ∀ j : Fin n, j ∉ J → Multiplicative.toAdd h j = 0 := by
  constructor
  · intro hh
    refine Subgroup.closure_induction ?_ (by simp)
      (fun _ _ _ _ hx hy j hj ↦ by simp [hx j hj, hy j hj])
      (fun _ _ hx j hj ↦ by simp [hx j hj]) hh
    rintro _ ⟨k, hk, rfl⟩ j hj; simp [Pi.single_eq_of_ne (fun heq : j = k ↦ hj (heq ▸ hk))]
  · intro hh
    choose z hz using fun j : Fin n ↦ ZMod.intCast_surjective (Multiplicative.toAdd h j)
    have hprod : h = ∏ j ∈ J, cubeBasis p n j ^ z j := by
      apply Multiplicative.toAdd.injective; ext k; rw [toAdd_prod, Finset.sum_apply]
      have hterm : ∀ j ∈ J, Multiplicative.toAdd (cubeBasis p n j ^ z j) k =
          Pi.single (M := fun _ ↦ ZMod p) j (Multiplicative.toAdd h j) k := by
        intro j _; rw [toAdd_zpow, toAdd_cubeBasis, Pi.smul_apply, Pi.single_apply, Pi.single_apply]
        split_ifs <;> simp [zsmul_eq_mul, hz j]
      rw [Finset.sum_congr rfl hterm]
      by_cases hk : k ∈ J
      · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne (Ne.symm hjk)])
          (fun h' ↦ (h' hk).elim)]; simp
      · rw [hh k hk, Finset.sum_eq_zero]
        intro j hj; simp [Pi.single_eq_of_ne (fun heq : k = j ↦ hk (heq ▸ hj))]
    rw [hprod]
    exact Subgroup.prod_mem _ fun j hj ↦ Subgroup.zpow_mem _
      (Subgroup.subset_closure (show cubeBasis p n j ∈ cubeBasis p n '' (J : Set (Fin n))
        from ⟨j, hj, rfl⟩)) (z j)

theorem cubeBasis_mem_coordFace_iff {p n : ℕ} (hp : p.Prime) (J : Finset (Fin n)) (j : Fin n) :
    cubeBasis p n j ∈ coordFace p n J ↔ j ∈ J := by
  have : Fact p.Prime := ⟨hp⟩; rw [mem_coordFace_iff]
  refine ⟨fun h ↦ by_contra fun hj ↦ by simpa using h j hj, fun hj k hk ↦ ?_⟩
  simp [Pi.single_eq_of_ne (fun heq : k = j ↦ hk (heq ▸ hj))]

@[simp] theorem coordFace_empty (p n : ℕ) : coordFace p n ∅ = ⊥ := by
  rw [coordFace_def, Finset.coe_empty, Set.image_empty, Subgroup.closure_empty]
@[simp] theorem coordFace_univ (p n : ℕ) : coordFace p n Finset.univ = ⊤ := by
  ext h; simp [mem_coordFace_iff]
theorem coordFace_mono {p n : ℕ} {J₁ J₂ : Finset (Fin n)} (hJ : J₁ ⊆ J₂) :
    coordFace p n J₁ ≤ coordFace p n J₂ :=
  Subgroup.closure_mono (Set.image_mono (Finset.coe_subset.mpr hJ))
theorem closure_cubeBasisSet (p n : ℕ) : Subgroup.closure (cubeBasisSet p n) = ⊤ := by
  have hset : cubeBasisSet p n = cubeBasis p n '' ((Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
    by simp [cubeBasisSet_def]
  rw [hset, ← coordFace_def, coordFace_univ]

/-- The line (cyclic subgroup) $\langle h \rangle$ through `1` generated by `h : DiceCube p n`. -/
def cubeLine (p n : ℕ) (h : DiceCube p n) : Subgroup (DiceCube p n) := Subgroup.zpowers h

theorem cubeLine_def (p n : ℕ) (h : DiceCube p n) : cubeLine p n h = Subgroup.zpowers h := by rfl
theorem self_mem_cubeLine (p n : ℕ) (h : DiceCube p n) : h ∈ cubeLine p n h :=
  Subgroup.mem_zpowers h

theorem mem_cubeLine_iff {p n : ℕ} (hp : p.Prime) (h x : DiceCube p n) :
    x ∈ cubeLine p n h ↔ ∃ k : Fin p, x = h ^ (k : ℕ) := by
  rw [cubeLine_def, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨m, rfl⟩
    have hp0 : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
    have hmod_nonneg : 0 ≤ m % (p : ℤ) := Int.emod_nonneg m (ne_of_gt hp0)
    have hmod_lt : m % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos m hp0
    let k : Fin p := ⟨(m % (p : ℤ)).toNat, by omega⟩
    have hm : m = (p : ℤ) * (m / (p : ℤ)) + (k : ℕ) := by
      have hdiv := Int.mul_ediv_add_emod m (p : ℤ)
      have hk : ((k : ℕ) : ℤ) = m % (p : ℤ) := Int.toNat_of_nonneg hmod_nonneg; omega
    refine ⟨k, ?_⟩
    conv_lhs => rw [hm, zpow_add, zpow_mul, zpow_natCast, diceCube_pow_eq_one, one_zpow,
      one_mul, zpow_natCast]
  · rintro ⟨k, rfl⟩; exact ⟨(k : ℕ), zpow_natCast h k⟩

theorem natCard_cubeLine {p n : ℕ} (hp : p.Prime) {h : DiceCube p n} (hh : h ≠ 1) :
    Nat.card (cubeLine p n h) = p := by
  rw [cubeLine_def, Nat.card_zpowers, orderOf_diceCube_of_ne_one hp hh]

private lemma exists_fin_superset_card_eq {n d : ℕ} (J : Finset (Fin n)) (hJ : J.card ≤ d)
    (hd : d ≤ n) : ∃ J' : Finset (Fin n), J ⊆ J' ∧ J'.card = d := by
  have hcomp : d - J.card ≤ (Finset.univ \ J).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hcomp
  refine ⟨J ∪ K, Finset.subset_union_left, ?_⟩
  rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hKsub), hKcard]; omega

/-! ### `DiceRoll` and the Spherically Homogeneous Tree Action -/

/-- A dice roll sequence specifying primes `p i`, positive dimensions `N i`, and injective
nonidentity defining points `y i : Fin (N (i + 1)) → DiceCube (p i) (N i)` at each level. -/
@[ext] structure DiceRoll where
  /-- Sequence of primes $(p_i)_{i \ge 0}$ for the cubes $H_i = \mathbf{C}_{p_i}^{N_i}$. -/
  p : ℕ → ℕ
  /-- Sequence of positive cube dimensions $(N_i)_{i \ge 0}$. -/
  N : ℕ → ℕ
  /-- Every $p_i$ is prime. -/
  prime_p : ∀ i, (p i).Prime
  /-- Every cube dimension $N_i$ is positive. -/
  pos_N : ∀ i, 0 < N i
  /-- Defining points $y_{i, j} \in H_i$ ($0 \le j < N_{i+1}$) chosen at step $i$. -/
  y : ∀ i, Fin (N (i + 1)) → DiceCube (p i) (N i)
  /-- Every defining point is nonidentity. -/
  y_ne_one : ∀ i j, y i j ≠ 1
  /-- The defining points at each level are pairwise distinct. -/
  y_injective : ∀ i, Function.Injective (y i)

namespace DiceRoll

variable (R : DiceRoll)

/-- The level-`i` alphabet $H_i = \mathbf{C}_{p_i}^{N_i}$ of the spherically homogeneous tree. -/
abbrev alphabet (i : ℕ) : Type := DiceCube (R.p i) (R.N i)

theorem neZero_p (i : ℕ) : NeZero (R.p i) := ⟨(R.prime_p i).ne_zero⟩
theorem nontrivial_alphabet (i : ℕ) : Nontrivial (R.alphabet i) :=
  nontrivial_diceCube (R.prime_p i) (R.pos_N i)
theorem finite_alphabet (i : ℕ) : Finite (R.alphabet i) := by
  have : NeZero (R.p i) := R.neZero_p i; change Finite (Fin (R.N i) → ZMod (R.p i)); infer_instance
theorem alphabet_pow_p (i : ℕ) (h : R.alphabet i) : h ^ R.p i = 1 := diceCube_pow_eq_one h

/-- The set $Y_i \subset H_i \setminus \{1_i\}$ of defining points at level `i`. -/
def definingSet (i : ℕ) : Set (R.alphabet i) := Set.range (R.y i)

theorem definingSet_def (i : ℕ) : R.definingSet i = Set.range (R.y i) := by rfl
@[simp] theorem mem_definingSet_iff (i : ℕ) (x : R.alphabet i) :
    x ∈ R.definingSet i ↔ ∃ j : Fin (R.N (i + 1)), R.y i j = x := by rfl
theorem y_mem_definingSet (i : ℕ) (j : Fin (R.N (i + 1))) :
    R.y i j ∈ R.definingSet i := ⟨j, rfl⟩
theorem one_notMem_definingSet (i : ℕ) : (1 : R.alphabet i) ∉ R.definingSet i :=
  fun ⟨j, hj⟩ ↦ R.y_ne_one i j hj
theorem definingSet_nonempty (i : ℕ) : (R.definingSet i).Nonempty :=
  ⟨R.y i ⟨0, R.pos_N (i + 1)⟩, R.y_mem_definingSet i _⟩

/-- Canonical embedding of the cube $H_i$ as rooted automorphisms of the subtree at level `i`. -/
def rootedHom (i : ℕ) : R.alphabet i →* SphericalTreeAut R.alphabet i where
  toFun h := SphericalTreeAut.rootedAut (Equiv.mulLeft h)
  map_one' := by apply SphericalTreeAut.ext_wreath <;> [ext x; intro x] <;> simp
  map_mul' _ _ := by apply SphericalTreeAut.ext_wreath <;> [ext x; intro x] <;> simp

theorem rootedHom_apply (i : ℕ) (h : R.alphabet i) :
    R.rootedHom i h = SphericalTreeAut.rootedAut (Equiv.mulLeft h) := by rfl
@[simp] theorem firstLevelPerm_rootedHom (i : ℕ) (h : R.alphabet i) :
    (R.rootedHom i h).firstLevelPerm = Equiv.mulLeft h :=
  SphericalTreeAut.firstLevelPerm_rootedAut (Equiv.mulLeft h)
@[simp] theorem restrictLetter_rootedHom (i : ℕ) (h x : R.alphabet i) :
    (R.rootedHom i h).restrictLetter x = 1 :=
  SphericalTreeAut.restrictLetter_rootedAut (Equiv.mulLeft h) x

theorem rootedHom_injective (i : ℕ) : Function.Injective (R.rootedHom i) := by
  intro h₁ h₂ heq
  have hperm := congrArg SphericalTreeAut.firstLevelPerm heq
  simp only [firstLevelPerm_rootedHom] at hperm
  simpa using Equiv.congr_fun hperm 1

theorem rootedHom_pow_p (i : ℕ) (h : R.alphabet i) : R.rootedHom i h ^ R.p i = 1 := by
  rw [← map_pow, alphabet_pow_p, map_one]

theorem rootedHom_commute (i : ℕ) (h₁ h₂ : R.alphabet i) :
    Commute (R.rootedHom i h₁) (R.rootedHom i h₂) := by
  change R.rootedHom i h₁ * R.rootedHom i h₂ = R.rootedHom i h₂ * R.rootedHom i h₁
  rw [← map_mul, ← map_mul, mul_comm]

/-- The `j`-th standard rooted basis automorphism $a_{ij}$ at level `i`. -/
def basisAut (i : ℕ) (j : Fin (R.N i)) : SphericalTreeAut R.alphabet i :=
  R.rootedHom i (cubeBasis (R.p i) (R.N i) j)

theorem basisAut_def (i : ℕ) (j : Fin (R.N i)) :
    R.basisAut i j = R.rootedHom i (cubeBasis (R.p i) (R.N i) j) := by rfl
@[simp] theorem firstLevelPerm_basisAut (i : ℕ) (j : Fin (R.N i)) :
    (R.basisAut i j).firstLevelPerm = Equiv.mulLeft (cubeBasis (R.p i) (R.N i) j) :=
  R.firstLevelPerm_rootedHom i (cubeBasis (R.p i) (R.N i) j)
@[simp] theorem restrictLetter_basisAut (i : ℕ) (j : Fin (R.N i)) (x : R.alphabet i) :
    (R.basisAut i j).restrictLetter x = 1 :=
  R.restrictLetter_rootedHom i (cubeBasis (R.p i) (R.N i) j) x
theorem basisAut_pow_p (i : ℕ) (j : Fin (R.N i)) : R.basisAut i j ^ R.p i = 1 :=
  R.rootedHom_pow_p i (cubeBasis (R.p i) (R.N i) j)

theorem basisAut_ne_one (i : ℕ) (j : Fin (R.N i)) : R.basisAut i j ≠ 1 := fun h ↦
  cubeBasis_ne_one (R.prime_p i) j (R.rootedHom_injective i (by simpa [basisAut_def] using h))

theorem orderOf_basisAut (i : ℕ) (j : Fin (R.N i)) : orderOf (R.basisAut i j) = R.p i := by
  have : Fact (R.p i).Prime := ⟨R.prime_p i⟩
  exact orderOf_eq_prime (R.basisAut_pow_p i j) (R.basisAut_ne_one i j)

/-- The standard rooted basis set $A_i \subset \mathrm{Aut}\,T_{\langle i \rangle}$. -/
def basisAutSet (i : ℕ) : Set (SphericalTreeAut R.alphabet i) := Set.range (R.basisAut i)

theorem basisAutSet_def (i : ℕ) : R.basisAutSet i = Set.range (R.basisAut i) := by rfl
@[simp] theorem mem_basisAutSet_iff (i : ℕ) (g : SphericalTreeAut R.alphabet i) :
    g ∈ R.basisAutSet i ↔ ∃ j : Fin (R.N i), R.basisAut i j = g := by rfl

theorem closure_basisAutSet (i : ℕ) :
    Subgroup.closure (R.basisAutSet i) = (R.rootedHom i).range := by
  have himg : R.basisAutSet i = R.rootedHom i '' cubeBasisSet (R.p i) (R.N i) := by
    ext g; simp [basisAut_def]
  rw [himg, ← MonoidHom.map_closure, closure_cubeBasisSet]; ext g; simp

/-! ### Directed Automorphisms, Order Relations, Dice Groups, and Conjugates -/

private noncomputable def directedAction (forward : Bool) :
    {i : ℕ} → SphericalWord R.alphabet i → SphericalWord R.alphabet i
  | _, .nil => .nil
  | i, .cons x v => by
      classical
      exact .cons x (
        if x = 1 then directedAction forward v
        else if h : ∃ j : Fin (R.N (i + 1)), R.y i j = x then
          let g := R.basisAut (i + 1) h.choose
          (if forward then g else g⁻¹) v
        else v)

private lemma directedAction_inv (forward : Bool) :
    ∀ {i : ℕ} (v : SphericalWord R.alphabet i),
      R.directedAction (!forward) (R.directedAction forward v) = v
  | _, .nil => rfl
  | i, .cons x v => by
      classical
      simp only [directedAction]; congr 1
      by_cases hx : x = 1
      · simp only [hx, ↓reduceIte]; exact directedAction_inv forward v
      · by_cases hy : ∃ j : Fin (R.N (i + 1)), R.y i j = x
        · simp only [hx, ↓reduceIte, hy, ↓reduceDIte]; cases forward <;> simp
        · simp only [hx, ↓reduceIte, hy, ↓reduceDIte]

private lemma length_directedAction :
    ∀ {i : ℕ} (v : SphericalWord R.alphabet i), (R.directedAction true v).length = v.length
  | _, .nil => rfl
  | i, .cons x v => by
      classical
      simp only [directedAction, SphericalWord.length_cons]; congr 1
      split_ifs with hx hy
      · exact length_directedAction v
      · simp
      · rfl

private lemma isPrefix_directedAction {i : ℕ} {v w : SphericalWord R.alphabet i}
    (hvw : v.IsPrefix w) : (R.directedAction true v).IsPrefix (R.directedAction true w) := by
  induction hvw with
  | nil => exact SphericalWord.nil_isPrefix _
  | @cons k x v w hvw ih =>
      classical
      simp only [directedAction]; apply SphericalWord.IsPrefix.cons
      split_ifs with hx hy
      · exact ih
      · exact (R.basisAut (k + 1) hy.choose).isPrefix_apply hvw
      · exact hvw

/-- The directed automorphism $w_i \in \mathrm{Aut}\,T_{\langle i \rangle}$ determined recursively
by placing $w_{i+1}$ at $1_i$, $a_{i+1, j}$ at $y_{i, j}$, and $1$ elsewhere. -/
noncomputable def directedAut (i : ℕ) : SphericalTreeAut R.alphabet i :=
  ⟨{ toFun := R.directedAction true
     invFun := R.directedAction false
     left_inv := R.directedAction_inv true
     right_inv := R.directedAction_inv false },
   mem_sphericalTreeAutSubgroup_iff.mpr <|
     isSphericalTreeAutPerm_iff.mpr
       ⟨R.length_directedAction, fun _ _ h ↦ R.isPrefix_directedAction h⟩⟩

private lemma directedAut_apply_cons (i : ℕ) (x : R.alphabet i)
    (v : SphericalWord R.alphabet (i + 1)) :
    R.directedAut i (.cons x v) = R.directedAction true (.cons x v) := rfl

@[simp] theorem firstLevelPerm_directedAut (i : ℕ) : (R.directedAut i).firstLevelPerm = 1 := by
  apply Equiv.ext; intro x
  have h2 := R.directedAut_apply_cons i x .nil
  rw [(R.directedAut i).apply_singleton x] at h2
  simp only [directedAction] at h2
  exact (SphericalWord.cons.inj h2).1

@[simp] theorem restrictLetter_directedAut_one (i : ℕ) :
    (R.directedAut i).restrictLetter 1 = R.directedAut (i + 1) := by
  ext v
  have h1 := (R.directedAut i).apply_cons 1 v
  rw [firstLevelPerm_directedAut, Equiv.Perm.one_apply] at h1
  have h2 := R.directedAut_apply_cons i 1 v; rw [h1] at h2
  simp only [directedAction, ite_true] at h2
  exact (SphericalWord.cons.inj h2).2

@[simp] theorem restrictLetter_directedAut_y (i : ℕ) (j : Fin (R.N (i + 1))) :
    (R.directedAut i).restrictLetter (R.y i j) = R.basisAut (i + 1) j := by
  ext v
  have h1 := (R.directedAut i).apply_cons (R.y i j) v
  rw [firstLevelPerm_directedAut, Equiv.Perm.one_apply] at h1
  have h2 := R.directedAut_apply_cons i (R.y i j) v; rw [h1] at h2
  classical
  have hy1 : R.y i j ≠ 1 := R.y_ne_one i j
  have hex : ∃ j' : Fin (R.N (i + 1)), R.y i j' = R.y i j := ⟨j, rfl⟩
  simp only [directedAction, hy1, ↓reduceIte, hex, ↓reduceDIte] at h2
  have hchoose : hex.choose = j := R.y_injective i hex.choose_spec
  simpa [hchoose] using (SphericalWord.cons.inj h2).2

theorem restrictLetter_directedAut_other (i : ℕ) {x : R.alphabet i}
    (h1 : x ≠ 1) (hy : x ∉ R.definingSet i) : (R.directedAut i).restrictLetter x = 1 := by
  ext v
  have hcons := (R.directedAut i).apply_cons x v
  rw [firstLevelPerm_directedAut, Equiv.Perm.one_apply] at hcons
  have h2 := R.directedAut_apply_cons i x v; rw [hcons] at h2
  classical
  have hnot : ¬ ∃ j : Fin (R.N (i + 1)), R.y i j = x := by simpa [mem_definingSet_iff] using hy
  simp only [directedAction, h1, ↓reduceIte, hnot, ↓reduceDIte] at h2
  exact (SphericalWord.cons.inj h2).2

theorem directedAut_eq_wreathMk (i : ℕ) :
    R.directedAut i = SphericalTreeAut.wreathMk 1 (R.directedAut i).restrictLetter := by
  rw [← R.firstLevelPerm_directedAut i, SphericalTreeAut.wreathMk_firstLevelPerm_restrictLetter]

theorem directedAut_ne_one (i : ℕ) : R.directedAut i ≠ 1 := by
  intro h
  let j : Fin (R.N (i + 1)) := ⟨0, R.pos_N (i + 1)⟩
  have hsec := congrArg (fun g : SphericalTreeAut R.alphabet i ↦ g.restrictLetter (R.y i j)) h
  simp only [restrictLetter_directedAut_y, SphericalTreeAut.one_restrictLetter] at hsec
  exact R.basisAut_ne_one (i + 1) j hsec

/-- If `q` is divisible by every prime `R.p k`, then the `q`-th power of `R.directedAut i` is `1`.
-/
theorem directedAut_pow_eq_one_of_dvd {q : ℕ} (hq : ∀ i, R.p i ∣ q) (i : ℕ) :
    R.directedAut i ^ q = 1 := by
  suffices ∀ {k : ℕ} (v : SphericalWord R.alphabet k), (R.directedAut k ^ q) v = v by
    ext v; exact this v
  intro k v
  induction v with
  | nil => exact SphericalTreeAut.apply_nil _
  | @cons k x w ih =>
      rw [SphericalTreeAut.apply_cons, SphericalTreeAut.firstLevelPerm_pow,
        firstLevelPerm_directedAut, one_pow, Equiv.Perm.one_apply,
        SphericalTreeAut.restrictLetter_pow_of_firstLevelPerm_eq_one
          (firstLevelPerm_directedAut R k)]
      congr 1
      by_cases hx1 : x = 1
      · subst hx1; rw [restrictLetter_directedAut_one]; exact ih
      · by_cases hxy : x ∈ R.definingSet k
        · rcases hxy with ⟨j, rfl⟩; rcases hq (k + 1) with ⟨m, hm⟩
          rw [restrictLetter_directedAut_y, hm, pow_mul, basisAut_pow_p, one_pow,
            SphericalTreeAut.one_apply]
        · rw [restrictLetter_directedAut_other R k hx1 hxy, one_pow, SphericalTreeAut.one_apply]

/-- When every prime `R.p k` belongs to a finite set `P`, the directed automorphism
`R.directedAut i` satisfies `w_i ^ (∏ r ∈ P, r) = 1`. -/
theorem directedAut_pow_prod_primes {P : Finset ℕ} (hpP : ∀ i, R.p i ∈ P) (i : ℕ) :
    R.directedAut i ^ (∏ r ∈ P, r) = 1 :=
  R.directedAut_pow_eq_one_of_dvd (fun k ↦ Finset.dvd_prod_of_mem id (hpP k)) i

/-- The level-`i` dice group $G_i = \langle w_i, A_i \rangle$ acting on $T_{\langle i \rangle}$. -/
noncomputable def groupAt (i : ℕ) : Subgroup (SphericalTreeAut R.alphabet i) :=
  Subgroup.closure (insert (R.directedAut i) (R.basisAutSet i))

theorem groupAt_def (i : ℕ) :
    R.groupAt i = Subgroup.closure (insert (R.directedAut i) (R.basisAutSet i)) := by rfl

/-- The dice group $G = G_0 = \langle w_0, A_0 \rangle \le \mathrm{Aut}\,T$. -/
noncomputable def group : Subgroup (SphericalTreeAut R.alphabet 0) := R.groupAt 0

theorem group_def : R.group = R.groupAt 0 := by rfl
theorem directedAut_mem_groupAt (i : ℕ) : R.directedAut i ∈ R.groupAt i :=
  Subgroup.subset_closure (Set.mem_insert _ _)
theorem basisAut_mem_groupAt (i : ℕ) (j : Fin (R.N i)) : R.basisAut i j ∈ R.groupAt i :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
theorem rootedHom_range_le_groupAt (i : ℕ) : (R.rootedHom i).range ≤ R.groupAt i :=
  R.closure_basisAutSet i ▸ Subgroup.closure_mono (Set.subset_insert _ _)
theorem rootedHom_mem_groupAt (i : ℕ) (h : R.alphabet i) : R.rootedHom i h ∈ R.groupAt i :=
  R.rootedHom_range_le_groupAt i ⟨h, rfl⟩

theorem restrictLetter_directedAut_mem_rootedHom_range (i : ℕ) {x : R.alphabet i} (hx : x ≠ 1) :
    (R.directedAut i).restrictLetter x ∈ (R.rootedHom (i + 1)).range := by
  by_cases hxy : x ∈ R.definingSet i
  · rcases hxy with ⟨j, rfl⟩
    rw [restrictLetter_directedAut_y]; exact ⟨cubeBasis (R.p (i + 1)) (R.N (i + 1)) j, rfl⟩
  · rw [restrictLetter_directedAut_other R i hx hxy]; exact one_mem _

theorem restrictLetter_directedAut_mem_groupAt (i : ℕ) (x : R.alphabet i) :
    (R.directedAut i).restrictLetter x ∈ R.groupAt (i + 1) := by
  by_cases hx1 : x = 1
  · subst hx1; rw [restrictLetter_directedAut_one]; exact R.directedAut_mem_groupAt (i + 1)
  · exact R.rootedHom_range_le_groupAt (i + 1)
      (R.restrictLetter_directedAut_mem_rootedHom_range i hx1)

/-- Every first-level section of an element of $G_i$ belongs to $G_{i+1}$. -/
theorem restrictLetter_mem_groupAt_succ (i : ℕ) {g : SphericalTreeAut R.alphabet i}
    (hg : g ∈ R.groupAt i) (x : R.alphabet i) : g.restrictLetter x ∈ R.groupAt (i + 1) := by
  induction hg using Subgroup.closure_induction generalizing x with
  | mem g hg =>
      rcases Set.mem_insert_iff.mp hg with rfl | ⟨j, rfl⟩
      · exact R.restrictLetter_directedAut_mem_groupAt i x
      · rw [restrictLetter_basisAut]; exact one_mem _
  | one => rw [SphericalTreeAut.one_restrictLetter]; exact one_mem _
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
      rw [SphericalTreeAut.restrictLetter_mul]; exact mul_mem (ih₁ (g₂.firstLevelPerm x)) (ih₂ x)
  | inv g _ ih =>
      rw [SphericalTreeAut.restrictLetter_inv]; exact inv_mem (ih (g⁻¹.firstLevelPerm x))

theorem firstLevelPerm_mem_groupAt (i : ℕ) {g : SphericalTreeAut R.alphabet i}
    (hg : g ∈ R.groupAt i) : ∃ h : R.alphabet i, g.firstLevelPerm = Equiv.mulLeft h := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
      rcases Set.mem_insert_iff.mp hg with rfl | ⟨j, rfl⟩
      · exact ⟨1, by ext x; simp⟩
      · exact ⟨cubeBasis (R.p i) (R.N i) j, R.firstLevelPerm_basisAut i j⟩
  | one => exact ⟨1, by ext x; simp⟩
  | mul _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨h₁, hh₁⟩; rcases ih₂ with ⟨h₂, hh₂⟩
      exact ⟨h₁ * h₂, by ext x; simp [SphericalTreeAut.firstLevelPerm_mul, hh₁, hh₂]⟩
  | inv _ _ ih =>
      rcases ih with ⟨h, hh⟩
      exact ⟨h⁻¹, by ext x; simp [SphericalTreeAut.firstLevelPerm_inv, hh]⟩

/-- Conjugate $v_\alpha = \alpha^{-1} w_i \alpha$ of $w_i$ by $\alpha \in H_i$. -/
noncomputable def wConj (i : ℕ) (α : R.alphabet i) : SphericalTreeAut R.alphabet i :=
  (R.rootedHom i α)⁻¹ * R.directedAut i * R.rootedHom i α

theorem wConj_def (i : ℕ) (α : R.alphabet i) :
    R.wConj i α = (R.rootedHom i α)⁻¹ * R.directedAut i * R.rootedHom i α := by rfl
@[simp] theorem wConj_one (i : ℕ) : R.wConj i 1 = R.directedAut i := by simp [wConj_def]
theorem wConj_mem_groupAt (i : ℕ) (α : R.alphabet i) : R.wConj i α ∈ R.groupAt i :=
  mul_mem (mul_mem (inv_mem (R.rootedHom_mem_groupAt i α)) (R.directedAut_mem_groupAt i))
    (R.rootedHom_mem_groupAt i α)
@[simp] theorem firstLevelPerm_wConj (i : ℕ) (α : R.alphabet i) :
    (R.wConj i α).firstLevelPerm = 1 := by
  apply Equiv.ext; intro x
  simp [wConj_def, SphericalTreeAut.firstLevelPerm_mul, SphericalTreeAut.firstLevelPerm_inv]
theorem wConj_conj_rootedHom (i : ℕ) (α β : R.alphabet i) :
    (R.rootedHom i β)⁻¹ * R.wConj i α * R.rootedHom i β = R.wConj i (α * β) := by
  simp only [wConj_def, map_mul, mul_inv_rev, mul_assoc]
/-- The first-level section of `R.wConj i α` at `β` equals the section of `R.directedAut i` at
`α * β`. -/
@[simp] theorem restrictLetter_wConj (i : ℕ) (α β : R.alphabet i) :
    (R.wConj i α).restrictLetter β = (R.directedAut i).restrictLetter (α * β) := by
  simp [wConj_def, SphericalTreeAut.restrictLetter_mul, SphericalTreeAut.restrictLetter_inv]
theorem restrictLetter_wConj_inv (i : ℕ) (α : R.alphabet i) :
    (R.wConj i α).restrictLetter α⁻¹ = R.directedAut (i + 1) := by simp
@[simp] theorem restrictLetter_wConj_pow (i : ℕ) (α β : R.alphabet i) (n : ℕ) :
    (R.wConj i α ^ n).restrictLetter β = (R.directedAut i).restrictLetter (α * β) ^ n := by
  rw [SphericalTreeAut.restrictLetter_pow_of_firstLevelPerm_eq_one (R.firstLevelPerm_wConj i α),
    restrictLetter_wConj]
@[simp] theorem restrictLetter_wConj_zpow (i : ℕ) (α β : R.alphabet i) (n : ℤ) :
    (R.wConj i α ^ n).restrictLetter β = (R.directedAut i).restrictLetter (α * β) ^ n := by
  rw [SphericalTreeAut.restrictLetter_zpow_of_firstLevelPerm_eq_one (R.firstLevelPerm_wConj i α),
    restrictLetter_wConj]
theorem wConj_pow_eq_one_of_dvd {q : ℕ} (hq : ∀ k, R.p k ∣ q) (i : ℕ) (α : R.alphabet i) :
    R.wConj i α ^ q = 1 := by
  have hconj : R.wConj i α = (R.rootedHom i α)⁻¹ * R.directedAut i * ((R.rootedHom i α)⁻¹)⁻¹ := by
    simp [wConj_def]
  rw [hconj, conj_pow, R.directedAut_pow_eq_one_of_dvd hq i, mul_one, mul_inv_cancel]
theorem wConj_pow_prod_primes {P : Finset ℕ} (hpP : ∀ k, R.p k ∈ P) (i : ℕ) (α : R.alphabet i) :
    R.wConj i α ^ (∏ r ∈ P, r) = 1 :=
  R.wConj_pow_eq_one_of_dvd (fun k ↦ Finset.dvd_prod_of_mem id (hpP k)) i α

/-! ### Lucky Dice Roll Conditions at Step `i` -/

/-- The coordinate face of $H_{m+1}$ spanned by basis vectors $a_{m+1, j}$ corresponding to
defining points $y_{m, j}$ lying in the subgroup $F \le H_m$. -/
def nextFace (m : ℕ) (F : Subgroup (R.alphabet m)) : Subgroup (R.alphabet (m + 1)) :=
  Subgroup.closure
    {a | ∃ j : Fin (R.N (m + 1)), R.y m j ∈ F ∧ a = cubeBasis (R.p (m + 1)) (R.N (m + 1)) j}

theorem nextFace_def (m : ℕ) (F : Subgroup (R.alphabet m)) :
    R.nextFace m F = Subgroup.closure
      {a | ∃ j : Fin (R.N (m + 1)),
        R.y m j ∈ F ∧ a = cubeBasis (R.p (m + 1)) (R.N (m + 1)) j} := by rfl

theorem nextFace_eq_coordFace_of_iff (m : ℕ) (F : Subgroup (R.alphabet m))
    (J : Finset (Fin (R.N (m + 1)))) (hJ : ∀ j, j ∈ J ↔ R.y m j ∈ F) :
    R.nextFace m F = coordFace (R.p (m + 1)) (R.N (m + 1)) J := by
  rw [nextFace_def, coordFace_def]; congr 1; ext a
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, hJ, eq_comm]

theorem nextFace_eq_coordFace (m : ℕ) (F : Subgroup (R.alphabet m)) [DecidablePred (· ∈ F)] :
    R.nextFace m F =
      coordFace (R.p (m + 1)) (R.N (m + 1)) (Finset.univ.filter fun j ↦ R.y m j ∈ F) :=
  R.nextFace_eq_coordFace_of_iff m F _ (by simp)

theorem mem_nextFace_of_y_mem (m : ℕ) {F : Subgroup (R.alphabet m)}
    {j : Fin (R.N (m + 1))} (hj : R.y m j ∈ F) :
    cubeBasis (R.p (m + 1)) (R.N (m + 1)) j ∈ R.nextFace m F := Subgroup.subset_closure ⟨j, hj, rfl⟩

theorem nextFace_le_iff (m : ℕ) {F : Subgroup (R.alphabet m)} {K : Subgroup (R.alphabet (m + 1))} :
    R.nextFace m F ≤ K ↔
      ∀ j : Fin (R.N (m + 1)), R.y m j ∈ F → cubeBasis (R.p (m + 1)) (R.N (m + 1)) j ∈ K := by
  rw [nextFace_def, Subgroup.closure_le]
  exact ⟨fun h j hj ↦ h ⟨j, hj, rfl⟩, fun h _ ⟨j, hj, ha⟩ ↦ ha ▸ h j hj⟩

theorem nextFace_mono (m : ℕ) {F₁ F₂ : Subgroup (R.alphabet m)} (h : F₁ ≤ F₂) :
    R.nextFace m F₁ ≤ R.nextFace m F₂ :=
  Subgroup.closure_mono fun _ ⟨j, hj, ha⟩ ↦ ⟨j, h hj, ha⟩

theorem nextFace_eq_bot_of_disjoint (m : ℕ) {F : Subgroup (R.alphabet m)}
    (h : R.definingSet m ∩ (F : Set (R.alphabet m)) = ∅) : R.nextFace m F = ⊥ := by
  rw [eq_bot_iff, nextFace_le_iff]; intro j hj
  have : R.y m j ∈ R.definingSet m ∩ (F : Set (R.alphabet m)) := ⟨R.y_mem_definingSet m j, hj⟩
  rw [h] at this; exact False.elim this

@[simp] theorem nextFace_bot (m : ℕ) : R.nextFace m ⊥ = ⊥ := by
  apply R.nextFace_eq_bot_of_disjoint; ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Subgroup.mem_bot,
    Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hx hx1 ↦ R.one_notMem_definingSet m (hx1 ▸ hx)

theorem restrictLetter_directedAut_mem_rootedHom_nextFace (m : ℕ)
    {F : Subgroup (R.alphabet m)} {x : R.alphabet m} (hx : x ∈ F) (hx1 : x ≠ 1) :
    (R.directedAut m).restrictLetter x ∈ (R.nextFace m F).map (R.rootedHom (m + 1)) := by
  by_cases hxy : x ∈ R.definingSet m
  · rcases hxy with ⟨j, rfl⟩; rw [restrictLetter_directedAut_y]
    exact ⟨cubeBasis (R.p (m + 1)) (R.N (m + 1)) j, R.mem_nextFace_of_y_mem m hx, rfl⟩
  · rw [restrictLetter_directedAut_other R m hx1 hxy]; exact one_mem _

/-- Recursive sequence of coordinate faces $\Pi_{i + k} \le H_{i + k}$ starting from $F_0$. -/
def faceSeq (i : ℕ) (F₀ : Subgroup (R.alphabet i)) : (k : ℕ) → Subgroup (R.alphabet (i + k))
  | 0 => F₀
  | k + 1 => R.nextFace (i + k) (faceSeq i F₀ k)

@[simp] theorem faceSeq_zero (i : ℕ) (F₀ : Subgroup (R.alphabet i)) :
    R.faceSeq i F₀ 0 = F₀ := by rfl
@[simp] theorem faceSeq_succ (i : ℕ) (F₀ : Subgroup (R.alphabet i)) (k : ℕ) :
    R.faceSeq i F₀ (k + 1) = R.nextFace (i + k) (R.faceSeq i F₀ k) := by rfl

/-- Defining points $Z_{i + k} = Y_{i + k} \cap \Pi_{i + k}$ in the `k`-th face from `(i, F₀)`. -/
def definingInFace (i : ℕ) (F₀ : Subgroup (R.alphabet i)) (k : ℕ) : Set (R.alphabet (i + k)) :=
  R.definingSet (i + k) ∩ (R.faceSeq i F₀ k : Set (R.alphabet (i + k)))

theorem definingInFace_def (i : ℕ) (F₀ : Subgroup (R.alphabet i)) (k : ℕ) :
    R.definingInFace i F₀ k =
      R.definingSet (i + k) ∩ (R.faceSeq i F₀ k : Set (R.alphabet (i + k))) := by rfl
theorem definingInFace_eq_empty_iff_disjoint (i : ℕ) (F₀ : Subgroup (R.alphabet i)) (k : ℕ) :
    R.definingInFace i F₀ k = ∅ ↔
      Disjoint (R.definingSet (i + k)) (R.faceSeq i F₀ k : Set (R.alphabet (i + k))) := by
  rw [definingInFace_def, Set.disjoint_iff_inter_eq_empty]
theorem faceSeq_succ_eq_bot_of_definingInFace_eq_empty (i : ℕ) (F₀ : Subgroup (R.alphabet i))
    {k : ℕ} (h : R.definingInFace i F₀ k = ∅) : R.faceSeq i F₀ (k + 1) = ⊥ :=
  R.nextFace_eq_bot_of_disjoint (i + k) h

theorem definingInFace_succ_eq_empty_of_eq_empty (i : ℕ) (F₀ : Subgroup (R.alphabet i))
    {k : ℕ} (h : R.definingInFace i F₀ k = ∅) : R.definingInFace i F₀ (k + 1) = ∅ := by
  rw [definingInFace_def, R.faceSeq_succ_eq_bot_of_definingInFace_eq_empty i F₀ h]; ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Subgroup.mem_bot,
    Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hx hx1 ↦ R.one_notMem_definingSet (i + (k + 1)) (hx1 ▸ hx)

theorem definingInFace_eq_empty_of_le (i : ℕ) (F₀ : Subgroup (R.alphabet i))
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (h : R.definingInFace i F₀ k₁ = ∅) :
    R.definingInFace i F₀ k₂ = ∅ := by
  induction hle with
  | refl => exact h
  | step _ ih => exact R.definingInFace_succ_eq_empty_of_eq_empty i F₀ ih

/-- Number of defining points at level `i` lying on the line $\langle h \rangle$ through `1_i`. -/
noncomputable def lineHitCount (i : ℕ) (h : R.alphabet i) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin (R.N (i + 1)) ↦
    R.y i j ∈ cubeLine (R.p i) (R.N i) h).card

theorem lineHitCount_eq_card (i : ℕ) (h : R.alphabet i)
    [DecidablePred fun j : Fin (R.N (i + 1)) ↦ R.y i j ∈ cubeLine (R.p i) (R.N i) h] :
    R.lineHitCount i h =
      (Finset.univ.filter fun j : Fin (R.N (i + 1)) ↦
        R.y i j ∈ cubeLine (R.p i) (R.N i) h).card := by
  unfold lineHitCount; congr 1; ext j; simp

theorem lineHitCount_le_one_iff (i : ℕ) (h : R.alphabet i) :
    R.lineHitCount i h ≤ 1 ↔
      ∀ j₁ j₂ : Fin (R.N (i + 1)),
        R.y i j₁ ∈ cubeLine (R.p i) (R.N i) h →
        R.y i j₂ ∈ cubeLine (R.p i) (R.N i) h → j₁ = j₂ := by
  classical
  rw [R.lineHitCount_eq_card i h, Finset.card_le_one]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun H j₁ j₂ h₁ h₂ ↦ H j₁ h₁ j₂ h₂, fun H j₁ h₁ j₂ h₂ ↦ H j₁ j₂ h₁ h₂⟩

/-- Maximum number $d_i = \max_{h \ne 1_i} |Y_i \cap \langle h \rangle|$ of defining points on a
single line through `1_i` in $H_i$. -/
noncomputable def maxLineHits (i : ℕ) : ℕ := by
  have : NeZero (R.p i) := R.neZero_p i
  classical
  exact (Finset.univ.filter fun h : R.alphabet i ↦ h ≠ 1).sup (R.lineHitCount i)

theorem lineHitCount_le_maxLineHits (i : ℕ) {h : R.alphabet i} (hh : h ≠ 1) :
    R.lineHitCount i h ≤ R.maxLineHits i := by
  have : NeZero (R.p i) := R.neZero_p i
  classical
  unfold maxLineHits
  exact Finset.le_sup (f := R.lineHitCount i) (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh⟩)

theorem card_line_hits_le_maxLineHits (i : ℕ) {h : R.alphabet i} (hh : h ≠ 1)
    [DecidablePred fun j : Fin (R.N (i + 1)) ↦ R.y i j ∈ cubeLine (R.p i) (R.N i) h] :
    (Finset.univ.filter fun j : Fin (R.N (i + 1)) ↦
      R.y i j ∈ cubeLine (R.p i) (R.N i) h).card ≤ R.maxLineHits i := by
  rw [← R.lineHitCount_eq_card i h]; exact R.lineHitCount_le_maxLineHits i hh

theorem maxLineHits_le_iff (i : ℕ) (d : ℕ) :
    R.maxLineHits i ≤ d ↔ ∀ h : R.alphabet i, h ≠ 1 → R.lineHitCount i h ≤ d := by
  have : NeZero (R.p i) := R.neZero_p i
  classical
  unfold maxLineHits; simp

theorem one_le_maxLineHits (i : ℕ) : 1 ≤ R.maxLineHits i := by
  classical
  let j₀ : Fin (R.N (i + 1)) := ⟨0, R.pos_N (i + 1)⟩
  have hpos : 1 ≤ R.lineHitCount i (R.y i j₀) := by
    rw [R.lineHitCount_eq_card i (R.y i j₀), Finset.one_le_card]
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, self_mem_cubeLine _ _ _⟩⟩
  exact hpos.trans (R.lineHitCount_le_maxLineHits i (R.y_ne_one i j₀))

theorem maxLineHits_le_N_succ (i : ℕ) : R.maxLineHits i ≤ R.N (i + 1) := by
  rw [R.maxLineHits_le_iff]; intro h _
  classical
  rw [R.lineHitCount_eq_card i h]; exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)

theorem maxLineHits_le_p_pred (i : ℕ) : R.maxLineHits i ≤ R.p i - 1 := by
  have : NeZero (R.p i) := R.neZero_p i; rw [R.maxLineHits_le_iff]; intro h hh
  classical
  rw [R.lineHitCount_eq_card i h]
  set S : Finset (Fin (R.N (i + 1))) :=
    Finset.univ.filter fun j ↦ R.y i j ∈ cubeLine (R.p i) (R.N i) h
  set L : Finset (R.alphabet i) := Finset.univ.filter fun x ↦ x ∈ cubeLine (R.p i) (R.N i) h
  have himg : S.image (R.y i) ⊆ L.erase 1 := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    exact Finset.mem_erase.mpr ⟨R.y_ne_one i j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩⟩
  have h1L : (1 : R.alphabet i) ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_mem _⟩
  have hcardL : L.card = R.p i := by
    have hcard : L.card = Fintype.card (cubeLine (R.p i) (R.N i) h) :=
      (Fintype.card_coe L).symm.trans
        (Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp [L]))
    rw [hcard, ← Nat.card_eq_fintype_card, natCard_cubeLine (R.prime_p i) hh]
  calc S.card = (S.image (R.y i)).card := (Finset.card_image_of_injective S (R.y_injective i)).symm
    _ ≤ (L.erase 1).card := Finset.card_le_card himg
    _ = L.card - 1 := Finset.card_erase_of_mem h1L
    _ = R.p i - 1 := by rw [hcardL]

end DiceRoll

/-- Lucky dice roll condition **D** at step `i`: for every line $\langle h \rangle$ through `1_i`,
the recursive face sequence terminates with empty defining-point intersection. -/
def IsLuckyD (R : DiceRoll) (i : ℕ) : Prop :=
  ∀ h : R.alphabet i, h ≠ 1 → ∃ k : ℕ, R.definingInFace i (cubeLine (R.p i) (R.N i) h) k = ∅

theorem isLuckyD_def (R : DiceRoll) (i : ℕ) :
    IsLuckyD R i = (∀ h : R.alphabet i, h ≠ 1 →
      ∃ k : ℕ, R.definingInFace i (cubeLine (R.p i) (R.N i) h) k = ∅) := by rfl
theorem isLuckyD_iff (R : DiceRoll) (i : ℕ) :
    IsLuckyD R i ↔ ∀ h : R.alphabet i, h ≠ 1 →
      ∃ k : ℕ, R.definingInFace i (cubeLine (R.p i) (R.N i) h) k = ∅ := by rfl

/-- Lucky dice roll condition **DD** at step `i`: for every line $\langle h \rangle$ through `1_i`,
the next-level coordinate face spanned by $Y_i \cap \langle h \rangle$ misses $Y_{i+1}$. -/
def IsLuckyDD (R : DiceRoll) (i : ℕ) : Prop :=
  ∀ h : R.alphabet i, h ≠ 1 → R.definingInFace i (cubeLine (R.p i) (R.N i) h) 1 = ∅

theorem isLuckyDD_def (R : DiceRoll) (i : ℕ) :
    IsLuckyDD R i = (∀ h : R.alphabet i, h ≠ 1 →
      R.definingInFace i (cubeLine (R.p i) (R.N i) h) 1 = ∅) := by rfl
theorem isLuckyDD_iff (R : DiceRoll) (i : ℕ) :
    IsLuckyDD R i ↔ ∀ h : R.alphabet i, h ≠ 1 →
      R.definingInFace i (cubeLine (R.p i) (R.N i) h) 1 = ∅ := by rfl

/-- Lucky dice roll condition **DDmax** at step `i`: every $d_i$-dimensional coordinate face of
$H_{i+1}$ through $1_{i+1}$ is disjoint from $Y_{i+1}$, where $d_i = \text{maxLineHits } R\,i$. -/
def IsLuckyDDMax (R : DiceRoll) (i : ℕ) : Prop :=
  ∀ J : Finset (Fin (R.N (i + 1))), J.card = R.maxLineHits i →
    Disjoint (R.definingSet (i + 1))
      (coordFace (R.p (i + 1)) (R.N (i + 1)) J : Set (R.alphabet (i + 1)))

theorem isLuckyDDMax_def (R : DiceRoll) (i : ℕ) :
    IsLuckyDDMax R i = (∀ J : Finset (Fin (R.N (i + 1))), J.card = R.maxLineHits i →
      Disjoint (R.definingSet (i + 1))
        (coordFace (R.p (i + 1)) (R.N (i + 1)) J : Set (R.alphabet (i + 1)))) := by rfl
theorem isLuckyDDMax_iff (R : DiceRoll) (i : ℕ) :
    IsLuckyDDMax R i ↔ ∀ J : Finset (Fin (R.N (i + 1))), J.card = R.maxLineHits i →
      Disjoint (R.definingSet (i + 1))
        (coordFace (R.p (i + 1)) (R.N (i + 1)) J : Set (R.alphabet (i + 1))) := by rfl

theorem isLuckyDDMax_iff_card_le (R : DiceRoll) (i : ℕ) :
    IsLuckyDDMax R i ↔ ∀ J : Finset (Fin (R.N (i + 1))), J.card ≤ R.maxLineHits i →
      Disjoint (R.definingSet (i + 1))
        (coordFace (R.p (i + 1)) (R.N (i + 1)) J : Set (R.alphabet (i + 1))) := by
  refine ⟨fun h J hJ ↦ ?_, fun h J hJ ↦ h J hJ.le⟩
  obtain ⟨J', hJJ', hcard⟩ := exists_fin_superset_card_eq J hJ (R.maxLineHits_le_N_succ i)
  exact (h J' hcard).mono_right (SetLike.coe_subset_coe.mpr (coordFace_mono hJJ'))

/-- Lucky dice roll condition **DDmax-1** at step `i`: every coordinate face of $H_{i+1}$ through
$1_{i+1}$ of dimension at most $p_i - 1$ is disjoint from $Y_{i+1}$. -/
def IsLuckyDDMax1 (R : DiceRoll) (i : ℕ) : Prop :=
  ∀ J : Finset (Fin (R.N (i + 1))), J.card ≤ R.p i - 1 →
    Disjoint (R.definingSet (i + 1))
      (coordFace (R.p (i + 1)) (R.N (i + 1)) J : Set (R.alphabet (i + 1)))

theorem isLuckyDDMax1_def (R : DiceRoll) (i : ℕ) :
    IsLuckyDDMax1 R i = (∀ J : Finset (Fin (R.N (i + 1))), J.card ≤ R.p i - 1 →
      Disjoint (R.definingSet (i + 1))
        (coordFace (R.p (i + 1)) (R.N (i + 1)) J : Set (R.alphabet (i + 1)))) := by rfl
theorem isLuckyDDMax1_iff (R : DiceRoll) (i : ℕ) :
    IsLuckyDDMax1 R i ↔ ∀ J : Finset (Fin (R.N (i + 1))), J.card ≤ R.p i - 1 →
      Disjoint (R.definingSet (i + 1))
        (coordFace (R.p (i + 1)) (R.N (i + 1)) J : Set (R.alphabet (i + 1))) := by rfl

theorem isLuckyDDMax1_iff_card_eq (R : DiceRoll) (i : ℕ) (hN : R.p i - 1 ≤ R.N (i + 1)) :
    IsLuckyDDMax1 R i ↔ ∀ J : Finset (Fin (R.N (i + 1))), J.card = R.p i - 1 →
      Disjoint (R.definingSet (i + 1))
        (coordFace (R.p (i + 1)) (R.N (i + 1)) J : Set (R.alphabet (i + 1))) := by
  refine ⟨fun h J hJ ↦ h J hJ.le, fun h J hJ ↦ ?_⟩
  obtain ⟨J', hJJ', hcard⟩ := exists_fin_superset_card_eq J hJ hN
  exact (h J' hcard).mono_right (SetLike.coe_subset_coe.mpr (coordFace_mono hJJ'))

/-- Lucky dice roll condition **DDmin** at step `i`: every line in $H_i$ through $1_i$ contains
at most one point of $Y_i$, and every coordinate axis of $H_{i+1}$ through $1_{i+1}$ is disjoint
from $Y_{i+1}$. -/
def IsLuckyDDMin (R : DiceRoll) (i : ℕ) : Prop :=
  (∀ h : R.alphabet i, h ≠ 1 → ∀ j₁ j₂ : Fin (R.N (i + 1)),
    R.y i j₁ ∈ cubeLine (R.p i) (R.N i) h → R.y i j₂ ∈ cubeLine (R.p i) (R.N i) h → j₁ = j₂) ∧
  ∀ j : Fin (R.N (i + 1)),
    Disjoint (R.definingSet (i + 1))
      (coordFace (R.p (i + 1)) (R.N (i + 1)) {j} : Set (R.alphabet (i + 1)))

theorem isLuckyDDMin_def (R : DiceRoll) (i : ℕ) :
    IsLuckyDDMin R i =
      ((∀ h : R.alphabet i, h ≠ 1 → ∀ j₁ j₂ : Fin (R.N (i + 1)),
          R.y i j₁ ∈ cubeLine (R.p i) (R.N i) h →
          R.y i j₂ ∈ cubeLine (R.p i) (R.N i) h → j₁ = j₂) ∧
        ∀ j : Fin (R.N (i + 1)), Disjoint (R.definingSet (i + 1))
          (coordFace (R.p (i + 1)) (R.N (i + 1)) {j} : Set (R.alphabet (i + 1)))) := by rfl

theorem isLuckyDDMin_iff (R : DiceRoll) (i : ℕ) :
    IsLuckyDDMin R i ↔
      (∀ h : R.alphabet i, h ≠ 1 → ∀ j₁ j₂ : Fin (R.N (i + 1)),
        R.y i j₁ ∈ cubeLine (R.p i) (R.N i) h →
        R.y i j₂ ∈ cubeLine (R.p i) (R.N i) h → j₁ = j₂) ∧
      ∀ j : Fin (R.N (i + 1)), Disjoint (R.definingSet (i + 1))
        (coordFace (R.p (i + 1)) (R.N (i + 1)) {j} : Set (R.alphabet (i + 1))) := by rfl

theorem isLuckyDDMin_iff_lineHitCount (R : DiceRoll) (i : ℕ) :
    IsLuckyDDMin R i ↔
      (∀ h : R.alphabet i, h ≠ 1 → R.lineHitCount i h ≤ 1) ∧
      ∀ j : Fin (R.N (i + 1)), Disjoint (R.definingSet (i + 1))
        (coordFace (R.p (i + 1)) (R.N (i + 1)) {j} : Set (R.alphabet (i + 1))) := by
  simp only [isLuckyDDMin_iff, DiceRoll.lineHitCount_le_one_iff]

theorem isLuckyDDMin_iff_maxLineHits (R : DiceRoll) (i : ℕ) :
    IsLuckyDDMin R i ↔
      R.maxLineHits i = 1 ∧
      ∀ j : Fin (R.N (i + 1)), Disjoint (R.definingSet (i + 1))
        (coordFace (R.p (i + 1)) (R.N (i + 1)) {j} : Set (R.alphabet (i + 1))) := by
  rw [isLuckyDDMin_iff_lineHitCount, ← R.maxLineHits_le_iff i 1]
  have h1 := R.one_le_maxLineHits i
  exact ⟨fun ⟨hle, hax⟩ ↦ ⟨le_antisymm hle h1, hax⟩, fun ⟨heq, hax⟩ ↦ ⟨heq.le, hax⟩⟩

/-! #### Implication Chain Between Lucky Roll Conditions -/

/-- Condition **DD** implies condition **D** (termination at step $1$). -/
theorem IsLuckyDD.isLuckyD {R : DiceRoll} {i : ℕ} (h : IsLuckyDD R i) : IsLuckyD R i :=
  fun x hx ↦ ⟨1, h x hx⟩

/-- Condition **DDmax** implies condition **DD**. -/
theorem IsLuckyDDMax.isLuckyDD {R : DiceRoll} {i : ℕ} (h : IsLuckyDDMax R i) : IsLuckyDD R i := by
  intro x hx
  classical
  rw [DiceRoll.definingInFace_eq_empty_iff_disjoint, DiceRoll.faceSeq_succ, DiceRoll.faceSeq_zero,
    R.nextFace_eq_coordFace]
  exact (isLuckyDDMax_iff_card_le R i).mp h _ (R.card_line_hits_le_maxLineHits i hx)

/-- Condition **DDmax-1** implies condition **DDmax**. -/
theorem IsLuckyDDMax1.isLuckyDDMax {R : DiceRoll} {i : ℕ} (h : IsLuckyDDMax1 R i) :
    IsLuckyDDMax R i := fun J hJ ↦ h J (hJ ▸ R.maxLineHits_le_p_pred i)

/-- Condition **DDmin** implies condition **DDmax**. -/
theorem IsLuckyDDMin.isLuckyDDMax {R : DiceRoll} {i : ℕ} (h : IsLuckyDDMin R i) :
    IsLuckyDDMax R i := by
  rcases (isLuckyDDMin_iff_maxLineHits R i).mp h with ⟨hmax, hax⟩
  intro J hJ; rw [hmax] at hJ
  rcases Finset.card_eq_one.mp hJ with ⟨j, rfl⟩
  exact hax j

/-- Condition **DDmax** implies condition **D**. -/
theorem IsLuckyDDMax.isLuckyD {R : DiceRoll} {i : ℕ} (h : IsLuckyDDMax R i) : IsLuckyD R i :=
  h.isLuckyDD.isLuckyD

/-- Condition **DDmax-1** implies condition **DD**. -/
theorem IsLuckyDDMax1.isLuckyDD {R : DiceRoll} {i : ℕ} (h : IsLuckyDDMax1 R i) : IsLuckyDD R i :=
  h.isLuckyDDMax.isLuckyDD

/-- Condition **DDmax-1** implies condition **D**. -/
theorem IsLuckyDDMax1.isLuckyD {R : DiceRoll} {i : ℕ} (h : IsLuckyDDMax1 R i) : IsLuckyD R i :=
  h.isLuckyDDMax.isLuckyD

/-- Condition **DDmin** implies condition **DD**. -/
theorem IsLuckyDDMin.isLuckyDD {R : DiceRoll} {i : ℕ} (h : IsLuckyDDMin R i) : IsLuckyDD R i :=
  h.isLuckyDDMax.isLuckyDD

/-- Condition **DDmin** implies condition **D**. -/
theorem IsLuckyDDMin.isLuckyD {R : DiceRoll} {i : ℕ} (h : IsLuckyDDMin R i) : IsLuckyD R i :=
  h.isLuckyDDMax.isLuckyD

end Papers.arxiv_2504_00838
