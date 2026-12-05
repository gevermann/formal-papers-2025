module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, "Distribution of
   $\theta-$powers and their sums", arXiv:2503.15789, https://arxiv.org/abs/2503.15789. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Real.BesicovitchNthRoot
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.FieldTheory.Galois.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Radical Lattices and Galois Lower Bounds

Formalization of the radical lattice notation and the Galois-theoretic Diophantine lower bound
from `main.tex` (Section 2 and Section 3).

## Main declarations

* `Papers.arxiv_2503_15789.nthPrime`: the $j$-th prime $p_j$ with $p_0 = 1$, $p_1 = 2$,
  $p_2 = 3$, and so on.
* `Papers.arxiv_2503_15789.primePowerSet`, `Papers.arxiv_2503_15789.primePowerSetPos`:
  the sets $P_\xi = \{\prod_{j=1}^\xi p_j^{a_j} : 0 \le a_j < d\}$ and
  $P_\xi^* = P_\xi \setminus \{1\}$ of cardinalities $d^\xi$ and $d^\xi - 1$.
* `Papers.arxiv_2503_15789.radicalEval`, `Papers.arxiv_2503_15789.radicalLattice`,
  `Papers.arxiv_2503_15789.radicalLatticeNonzero`: the $\mathbb{Z}$-module
  $S_\xi = \{\sum_{f \in P_\xi^*} c_f \sqrt[d]{f} : c_f \in \mathbb{Z}\}$ and $S_\xi^*$, with
  injectivity `radicalEval_injective` via `Real.linearIndependent_prod_rpow_prime_lt`.
* `Papers.arxiv_2503_15789.coeffOf`, `Papers.arxiv_2503_15789.coeffSupNorm`: coefficient
  extraction and supremum norm $M(w) = \max_{f \in P_\xi^*} |c_f|$ on $S_\xi$.
* `Papers.arxiv_2503_15789.cyclotomicRadicalField`,
  `Papers.arxiv_2503_15789.isGalois_cyclotomicRadicalField`: Galois property of
  $\mathbb{Q}(\zeta_d, \sqrt[d]{p_1}, \dots, \sqrt[d]{p_\xi}) / \mathbb{Q}$.
* `Papers.arxiv_2503_15789.exists_pos_mul_rpow_le_distInt_radicalLatticeNonzero`: the lower
  bound $\|w\| \gg M(w)^{-d^\xi + 1}$ for nonzero elements $w \in S_\xi^*$.

## Source correspondence

* `main.tex` (`\label{Notation}`, lines 372–386):
  `nthPrime`, `primePowerSet`, `primePowerSetPos`, `radicalEval`, `radicalLattice`,
  `radicalLatticeNonzero`, `coeffSupNorm`.
* `main.tex` (`\label{Galois}`, lines 388–405):
  `cyclotomicRadicalField`, `isGalois_cyclotomicRadicalField`.
* `main.tex` (`\label{LowerBound}`, lines 412–425):
  `exists_pos_mul_rpow_le_distInt_radicalLatticeNonzero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_15789

/-! ### Prime enumeration and radical bases -/

/-- The $j$-th prime sequence $p_j$, with $p_0 = 1$, $p_1 = 2$, $p_2 = 3$, etc. -/
noncomputable def nthPrime (j : ℕ) : ℕ :=
  if j = 0 then 1 else Nat.nth Nat.Prime (j - 1)

/-- Definitional equality for `nthPrime`. -/
theorem nthPrime_def (j : ℕ) :
    nthPrime j = if j = 0 then 1 else Nat.nth Nat.Prime (j - 1) := by rfl

@[simp, grind =]
theorem nthPrime_zero : nthPrime 0 = 1 := by simp [nthPrime]

@[simp, grind =]
theorem nthPrime_succ (j : ℕ) : nthPrime (j + 1) = Nat.nth Nat.Prime j := by
  simp [nthPrime]

/-- For every $j \ge 1$, `nthPrime j` is prime. -/
theorem nthPrime_prime {j : ℕ} (hj : 1 ≤ j) : (nthPrime j).Prime := by
  rcases Nat.exists_eq_add_of_le' hj with ⟨k, rfl⟩
  rw [nthPrime_succ]
  exact Nat.prime_nth_prime k

/-- `nthPrime` is strictly increasing on $\{j \in \mathbb{N} : j \ge 1\}$. -/
theorem strictMonoOn_nthPrime : StrictMonoOn nthPrime (Set.Ici 1) := by
  intro a ha b hb hab
  rcases Nat.exists_eq_add_of_le' ha with ⟨a', rfl⟩
  rcases Nat.exists_eq_add_of_le' hb with ⟨b', rfl⟩
  rw [nthPrime_succ, nthPrime_succ]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

/-- The set $P_\xi = \{\prod_{j=1}^\xi p_j^{a_j} : a_j \in \{0, \dots, d - 1\}\}$. -/
noncomputable def primePowerSet (ξ d : ℕ) : Finset ℕ :=
  (Fintype.piFinset fun _ : Fin ξ ↦ Finset.range d).image
    (fun a ↦ ∏ j : Fin ξ, nthPrime (j.1 + 1) ^ a j)

/-- Definitional equality for `primePowerSet`. -/
theorem primePowerSet_def (ξ d : ℕ) :
    primePowerSet ξ d =
      (Fintype.piFinset fun _ : Fin ξ ↦ Finset.range d).image
        (fun a ↦ ∏ j : Fin ξ, nthPrime (j.1 + 1) ^ a j) := by rfl

/-- The punctured set $P_\xi^* = P_\xi \setminus \{1\}$. -/
noncomputable def primePowerSetPos (ξ d : ℕ) : Finset ℕ :=
  (primePowerSet ξ d).erase 1

/-- Definitional equality for `primePowerSetPos`. -/
theorem primePowerSetPos_def (ξ d : ℕ) :
    primePowerSetPos ξ d = (primePowerSet ξ d).erase 1 := by rfl

private lemma nthPrime_succ_inj {ξ : ℕ} :
    Function.Injective (fun j : Fin ξ ↦ nthPrime (j.1 + 1)) := by
  intro i j hij
  have hi : 1 ≤ i.1 + 1 := Nat.le_add_left 1 i.1
  have hj : 1 ≤ j.1 + 1 := Nat.le_add_left 1 j.1
  have hval : i.1 + 1 = j.1 + 1 := strictMonoOn_nthPrime.injOn hi hj hij
  exact Fin.ext (by omega)

private lemma factorization_prod_nthPrime {ξ : ℕ} (a : Fin ξ → ℕ) (k : Fin ξ) :
    (∏ j : Fin ξ, nthPrime (j.1 + 1) ^ a j).factorization (nthPrime (k.1 + 1)) = a k := by
  have hnz : ∀ j ∈ (Finset.univ : Finset (Fin ξ)), nthPrime (j.1 + 1) ^ a j ≠ 0 := by
    intro j _
    exact pow_ne_zero _ (nthPrime_prime (Nat.le_add_left 1 j.1)).ne_zero
  rw [Nat.factorization_prod_apply hnz, Finset.sum_eq_single k]
  · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      (nthPrime_prime (Nat.le_add_left 1 k.1)).factorization_self, mul_one]
  · intro j _ hjk
    have hpj : (nthPrime (j.1 + 1)).Prime := nthPrime_prime (Nat.le_add_left 1 j.1)
    have hne : nthPrime (j.1 + 1) ≠ nthPrime (k.1 + 1) :=
      fun h ↦ hjk (nthPrime_succ_inj h)
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hpj.factorization,
      Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
  · intro hk_abs
    exact absurd (Finset.mem_univ k) hk_abs

private lemma prod_nthPrime_injective (ξ : ℕ) :
    Function.Injective (fun a : Fin ξ → ℕ ↦ ∏ j : Fin ξ, nthPrime (j.1 + 1) ^ a j) := by
  intro a b hab
  ext k
  have hfac := congrArg (fun n : ℕ ↦ n.factorization (nthPrime (k.1 + 1))) hab
  rwa [factorization_prod_nthPrime, factorization_prod_nthPrime] at hfac

@[simp, grind =]
theorem mem_primePowerSet_iff {ξ d f : ℕ} :
    f ∈ primePowerSet ξ d ↔
      ∃ a : Fin ξ → ℕ, (∀ j, a j < d) ∧ ∏ j : Fin ξ, nthPrime (j.1 + 1) ^ a j = f := by
  classical
  simp [primePowerSet, Fintype.mem_piFinset]

@[simp, grind =]
theorem mem_primePowerSetPos_iff {ξ d f : ℕ} :
    f ∈ primePowerSetPos ξ d ↔ f ∈ primePowerSet ξ d ∧ f ≠ 1 := by
  classical
  rw [primePowerSetPos_def, Finset.mem_erase, and_comm]

/-- For $d \ge 1$, the empty exponent vector gives $1 \in P_\xi$. -/
theorem one_mem_primePowerSet {ξ d : ℕ} (hd : 1 ≤ d) : 1 ∈ primePowerSet ξ d := by
  rw [mem_primePowerSet_iff]
  exact ⟨fun _ ↦ 0, fun _ ↦ hd, by simp⟩

/-- Cardinality $|P_\xi| = d^\xi$. -/
theorem card_primePowerSet (ξ d : ℕ) : (primePowerSet ξ d).card = d ^ ξ := by
  classical
  rw [primePowerSet_def, Finset.card_image_of_injective _ (prod_nthPrime_injective ξ),
    Fintype.card_piFinset_const, Finset.card_range]

/-- Cardinality $|P_\xi^*| = d^\xi - 1$ for $\xi \ge 1$ and $d \ge 2$. -/
theorem card_primePowerSetPos {ξ d : ℕ} (hξ : 1 ≤ ξ) (hd : 2 ≤ d) :
    (primePowerSetPos ξ d).card = d ^ ξ - 1 := by
  classical
  have hpow : d ^ ξ - 1 = (d * d ^ (ξ - 1)) - 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hξ]
  have hcard : (primePowerSet ξ d).card = d * d ^ (ξ - 1) := by
    rw [card_primePowerSet ξ d, ← pow_succ', Nat.sub_add_cancel hξ]
  rw [primePowerSetPos_def, Finset.card_erase_of_mem (one_mem_primePowerSet (by omega)),
    hcard, ← hpow]

/-- Nonemptiness of $P_\xi^*$ for $\xi \ge 1$ and $d \ge 2$. -/
theorem primePowerSetPos_nonempty {ξ d : ℕ} (hξ : 1 ≤ ξ) (hd : 2 ≤ d) :
    (primePowerSetPos ξ d).Nonempty := by
  rw [← Finset.card_pos, card_primePowerSetPos hξ hd]
  have h1 : 1 < d ^ ξ := one_lt_pow₀ (by omega) (by omega)
  omega

/-! ### Radical lattice $S_\xi$, linear independence, and coefficient norm $M(w)$ -/

/-- Evaluation of an integer linear combination $\sum_{f \in P_\xi^*} c_f \sqrt[d]{f}$ in
$\mathbb{R}$. -/
noncomputable def radicalEval (ξ d : ℕ) (c : primePowerSetPos ξ d → ℤ) : ℝ :=
  ∑ f : primePowerSetPos ξ d, (c f : ℝ) * (f.1 : ℝ) ^ ((1 : ℝ) / (d : ℝ))

/-- Definitional equality for `radicalEval`. -/
theorem radicalEval_def (ξ d : ℕ) (c : primePowerSetPos ξ d → ℤ) :
    radicalEval ξ d c =
      ∑ f : primePowerSetPos ξ d, (c f : ℝ) * (f.1 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by rfl

/-- The radical lattice $S_\xi = \{\sum_{f \in P_\xi^*} c_f \sqrt[d]{f} : c_f \in \mathbb{Z}\}$. -/
noncomputable def radicalLattice (ξ d : ℕ) : Set ℝ :=
  Set.range (radicalEval ξ d)

/-- Definitional equality for `radicalLattice`. -/
theorem radicalLattice_def (ξ d : ℕ) :
    radicalLattice ξ d = Set.range (radicalEval ξ d) := by rfl

/-- The nonzero elements $S_\xi^* = S_\xi \setminus \{0\}$. -/
noncomputable def radicalLatticeNonzero (ξ d : ℕ) : Set ℝ :=
  radicalLattice ξ d \ {0}

/-- Definitional equality for `radicalLatticeNonzero`. -/
theorem radicalLatticeNonzero_def (ξ d : ℕ) :
    radicalLatticeNonzero ξ d = radicalLattice ξ d \ {0} := by rfl

@[simp, grind =]
theorem mem_radicalLattice_iff {ξ d : ℕ} {w : ℝ} :
    w ∈ radicalLattice ξ d ↔ ∃ c : primePowerSetPos ξ d → ℤ, radicalEval ξ d c = w :=
  Iff.rfl

@[simp, grind =]
theorem mem_radicalLatticeNonzero_iff {ξ d : ℕ} {w : ℝ} :
    w ∈ radicalLatticeNonzero ξ d ↔ w ∈ radicalLattice ξ d ∧ w ≠ 0 := by
  simp [radicalLatticeNonzero_def, Set.mem_singleton_iff]

@[simp, grind =]
theorem radicalEval_zero (ξ d : ℕ) : radicalEval ξ d 0 = 0 := by
  simp [radicalEval]

/-- Additivity of `radicalEval` in the coefficient vector. -/
theorem radicalEval_add (ξ d : ℕ) (c₁ c₂ : primePowerSetPos ξ d → ℤ) :
    radicalEval ξ d (c₁ + c₂) = radicalEval ξ d c₁ + radicalEval ξ d c₂ := by
  simp only [radicalEval, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

/-- Negation compatibility of `radicalEval`. -/
theorem radicalEval_neg (ξ d : ℕ) (c : primePowerSetPos ξ d → ℤ) :
    radicalEval ξ d (-c) = -radicalEval ξ d c := by
  simp only [radicalEval, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

/-- Subtraction compatibility of `radicalEval`. -/
theorem radicalEval_sub (ξ d : ℕ) (c₁ c₂ : primePowerSetPos ξ d → ℤ) :
    radicalEval ξ d (c₁ - c₂) = radicalEval ξ d c₁ - radicalEval ξ d c₂ := by
  rw [sub_eq_add_neg, radicalEval_add, radicalEval_neg, ← sub_eq_add_neg]

/-- Integer scaling compatibility of `radicalEval`. -/
theorem radicalEval_zsmul (ξ d : ℕ) (k : ℤ) (c : primePowerSetPos ξ d → ℤ) :
    radicalEval ξ d (k • c) = (k : ℝ) * radicalEval ξ d c := by
  simp only [radicalEval, Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum]

/-- Zero belongs to `radicalLattice ξ d`. -/
theorem zero_mem_radicalLattice (ξ d : ℕ) : (0 : ℝ) ∈ radicalLattice ξ d :=
  ⟨0, radicalEval_zero ξ d⟩

/-- Closure of `radicalLattice ξ d` under addition. -/
theorem add_mem_radicalLattice {ξ d : ℕ} {u v : ℝ} (hu : u ∈ radicalLattice ξ d)
    (hv : v ∈ radicalLattice ξ d) : u + v ∈ radicalLattice ξ d := by
  rcases hu with ⟨c₁, rfl⟩
  rcases hv with ⟨c₂, rfl⟩
  exact ⟨c₁ + c₂, radicalEval_add ξ d c₁ c₂⟩

/-- Closure of `radicalLattice ξ d` under negation. -/
theorem neg_mem_radicalLattice {ξ d : ℕ} {u : ℝ} (hu : u ∈ radicalLattice ξ d) :
    -u ∈ radicalLattice ξ d := by
  rcases hu with ⟨c, rfl⟩
  exact ⟨-c, radicalEval_neg ξ d c⟩

/-- Closure of `radicalLattice ξ d` under subtraction. -/
theorem sub_mem_radicalLattice {ξ d : ℕ} {u v : ℝ} (hu : u ∈ radicalLattice ξ d)
    (hv : v ∈ radicalLattice ξ d) : u - v ∈ radicalLattice ξ d := by
  rcases hu with ⟨c₁, rfl⟩
  rcases hv with ⟨c₂, rfl⟩
  exact ⟨c₁ - c₂, radicalEval_sub ξ d c₁ c₂⟩

/-- Closure of `radicalLattice ξ d` under integer scaling. -/
theorem zsmul_mem_radicalLattice {ξ d : ℕ} (k : ℤ) {u : ℝ} (hu : u ∈ radicalLattice ξ d) :
    (k : ℝ) * u ∈ radicalLattice ξ d := by
  rcases hu with ⟨c, rfl⟩
  exact ⟨k • c, radicalEval_zsmul ξ d k c⟩

private lemma prod_nthPrime_rpow_eq {ξ d : ℕ} (a : Fin ξ → ℕ) :
    ((∏ j : Fin ξ, nthPrime (j.1 + 1) ^ a j : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) =
      ∏ j : Fin ξ, (nthPrime (j.1 + 1) : ℝ) ^ ((a j : ℝ) / (d : ℝ)) := by
  push_cast
  rw [← Real.finsetProd_rpow Finset.univ _ (fun j _ ↦ by positivity)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hp : (0 : ℝ) ≤ (nthPrime (j.1 + 1) : ℝ) := Nat.cast_nonneg _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp, mul_one_div]

/-- Any $\mathbb{Q}$-linear relation between `1` and the `primePowerSetPos` roots vanishes. -/
private lemma linearIndependent_one_insert_radicalBasis (ξ d : ℕ) (hd : 2 ≤ d)
    (c₀ : ℚ) (c : primePowerSetPos ξ d → ℚ)
    (hsum : c₀ • (1 : ℝ) + ∑ f : primePowerSetPos ξ d, c f • (f.1 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) = 0) :
    c₀ = 0 ∧ ∀ f, c f = 0 := by
  classical
  let S : Finset ℕ := (Finset.univ : Finset (Fin ξ)).image (fun j ↦ nthPrime (j.1 + 1))
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
    exact nthPrime_prime (Nat.le_add_left 1 j.1)
  have hli_S := Real.linearIndependent_prod_rpow_prime_lt (by omega : 0 < d) hS
  let e : Fin ξ ≃ S :=
    { toFun := fun j ↦ ⟨nthPrime (j.1 + 1), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
      invFun := fun p ↦ Classical.choose (Finset.mem_image.mp p.2)
      left_inv := fun j ↦ nthPrime_succ_inj (Classical.choose_spec (Finset.mem_image.mp
        (Finset.mem_image_of_mem (fun k : Fin ξ ↦ nthPrime (k.1 + 1)) (Finset.mem_univ j)))).2
      right_inv := fun p ↦ Subtype.ext
        (Classical.choose_spec (Finset.mem_image.mp p.2)).2 }
  let toExp : (Fin ξ → Fin d) → (S → Fin d) := fun a p ↦ a (e.symm p)
  have htoExp_inj : Function.Injective toExp := by
    intro a₁ a₂ h
    ext j
    exact congrArg Fin.val (by simpa [toExp] using congrFun h (e j))
  have hli_fin : LinearIndependent ℚ
      (fun a : Fin ξ → Fin d ↦
        ((∏ j : Fin ξ, nthPrime (j.1 + 1) ^ (a j : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))) := by
    have heq : (fun a : Fin ξ → Fin d ↦
        ((∏ j : Fin ξ, nthPrime (j.1 + 1) ^ (a j : ℕ) : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))) =
        (fun e₀ : S → Fin d ↦ ∏ p : S, (p.1 : ℝ) ^ (((e₀ p : ℕ) : ℝ) / (d : ℝ))) ∘ toExp := by
      ext a
      rw [Function.comp_apply, prod_nthPrime_rpow_eq]
      refine Fintype.prod_equiv e _ _ fun j ↦ ?_
      dsimp [toExp]
      rw [e.symm_apply_apply]
      rfl
    rw [heq]
    exact hli_S.comp toExp htoExp_inj
  let evalPow : (Fin ξ → Fin d) → ℕ := fun a ↦ ∏ j : Fin ξ, nthPrime (j.1 + 1) ^ (a j : ℕ)
  have hevalPow_inj : Function.Injective evalPow := by
    intro a₁ a₂ h
    ext j
    exact congrFun (prod_nthPrime_injective ξ h) j
  have hzero_val : evalPow (fun _ ↦ ⟨0, by omega⟩) = 1 := by simp [evalPow]
  have heq_one_iff : ∀ a : Fin ξ → Fin d, evalPow a = 1 ↔ a = fun _ ↦ ⟨0, by omega⟩ :=
    fun a ↦ ⟨fun h ↦ hevalPow_inj (h.trans hzero_val.symm), fun h ↦ h ▸ hzero_val⟩
  have himg : ∀ f : primePowerSetPos ξ d, ∃ a : Fin ξ → Fin d,
      a ≠ (fun _ ↦ ⟨0, by omega⟩) ∧ evalPow a = f.1 := by
    intro f
    have hf := mem_primePowerSetPos_iff.mp f.2
    rcases mem_primePowerSet_iff.mp hf.1 with ⟨a, ha_lt, ha_eq⟩
    let a' : Fin ξ → Fin d := fun j ↦ ⟨a j, ha_lt j⟩
    refine ⟨a', ?_, ha_eq⟩
    intro h0
    apply hf.2
    rw [← ha_eq]
    change evalPow a' = 1
    rw [heq_one_iff]
    exact h0
  let coeffFull : (Fin ξ → Fin d) → ℚ := fun a ↦
    if ha : a = fun _ ↦ ⟨0, by omega⟩ then c₀
    else if hmem : evalPow a ∈ primePowerSetPos ξ d then c ⟨evalPow a, hmem⟩
    else 0
  have hsum_full : ∑ a : Fin ξ → Fin d,
      coeffFull a • (evalPow a : ℝ) ^ ((1 : ℝ) / (d : ℝ)) = 0 := by
    let a0 : Fin ξ → Fin d := fun _ ↦ ⟨0, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a0)]
    have ha0_term : coeffFull a0 • (evalPow a0 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) = c₀ • (1 : ℝ) := by
      simp [coeffFull, a0, hzero_val]
    rw [ha0_term]
    have hrest : ∑ a ∈ Finset.univ.erase a0,
        coeffFull a • (evalPow a : ℝ) ^ ((1 : ℝ) / (d : ℝ)) =
        ∑ f : primePowerSetPos ξ d, c f • (f.1 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
      refine Finset.sum_bij (fun a ha ↦ ⟨evalPow a, ?_⟩) ?_ ?_ ?_ ?_
      · have hne : a ≠ a0 := (Finset.mem_erase.mp ha).1
        refine mem_primePowerSetPos_iff.mpr ⟨?_, ?_⟩
        · rw [mem_primePowerSet_iff]
          exact ⟨fun j ↦ (a j : ℕ), fun j ↦ (a j).2, rfl⟩
        · exact fun h1 ↦ hne ((heq_one_iff a).mp h1)
      · intro a _
        exact Finset.mem_univ _
      · intro a₁ _ a₂ _ h
        exact hevalPow_inj (congrArg Subtype.val h)
      · intro f _
        obtain ⟨a, ha_ne, ha_eq⟩ := himg f
        exact ⟨a, Finset.mem_erase.mpr ⟨ha_ne, Finset.mem_univ a⟩, Subtype.ext ha_eq⟩
      · intro a ha
        have hne : a ≠ a0 := (Finset.mem_erase.mp ha).1
        have hmem : evalPow a ∈ primePowerSetPos ξ d := by
          refine mem_primePowerSetPos_iff.mpr ⟨mem_primePowerSet_iff.mpr
            ⟨fun j ↦ (a j : ℕ), fun j ↦ (a j).2, rfl⟩, fun h1 ↦ hne ((heq_one_iff a).mp h1)⟩
        have hc : coeffFull a = c ⟨evalPow a, hmem⟩ := by
          dsimp [coeffFull]
          split_ifs with h0
          · exact absurd h0 hne
          · rfl
        rw [hc]
    rw [hrest, hsum]
  rw [Fintype.linearIndependent_iff] at hli_fin
  have hzero_coeff := hli_fin coeffFull hsum_full
  refine ⟨?_, ?_⟩
  · have := hzero_coeff (fun _ ↦ ⟨0, by omega⟩)
    simpa [coeffFull] using this
  · intro f
    obtain ⟨a, ha_ne, ha_eq⟩ := himg f
    have h := hzero_coeff a
    have hmem : evalPow a ∈ primePowerSetPos ξ d := ha_eq ▸ f.2
    have hca : coeffFull a = c ⟨evalPow a, hmem⟩ := by
      dsimp [coeffFull]
      split_ifs with h0
      · exact absurd h0 ha_ne
      · rfl
    rw [hca] at h
    simpa [ha_eq] using h

/-- Injectivity of `radicalEval ξ d` for $d \ge 2$ via Besicovitch's theorem. -/
theorem radicalEval_injective {ξ d : ℕ} (hd : 2 ≤ d) : Function.Injective (radicalEval ξ d) := by
  intro c₁ c₂ h
  have hdiff : radicalEval ξ d (c₁ - c₂) = 0 := by
    rw [radicalEval_sub, h, sub_self]
  have hsum : (0 : ℚ) • (1 : ℝ) + ∑ f : primePowerSetPos ξ d,
      ((c₁ f - c₂ f : ℤ) : ℚ) • (f.1 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) = 0 := by
    rw [zero_smul, zero_add]
    simpa [radicalEval_def, Rat.smul_def] using hdiff
  have hz := (linearIndependent_one_insert_radicalBasis ξ d hd 0 _ hsum).2
  ext f
  have hfq : ((c₁ f - c₂ f : ℤ) : ℚ) = 0 := hz f
  exact sub_eq_zero.mp (Int.cast_injective hfq)

/-- Canonical coefficient vector of $w \in S_\xi$ (or $0$ if $w \notin S_\xi$). -/
noncomputable def coeffOf (ξ d : ℕ) (w : ℝ) : primePowerSetPos ξ d → ℤ :=
  @dite _ (w ∈ radicalLattice ξ d) (Classical.propDecidable _)
    (fun hw ↦ Classical.choose (mem_radicalLattice_iff.mp hw)) (fun _ ↦ 0)

/-- Definitional equality for `coeffOf`. -/
theorem coeffOf_def (ξ d : ℕ) (w : ℝ) :
    coeffOf ξ d w =
      @dite _ (w ∈ radicalLattice ξ d) (Classical.propDecidable _)
        (fun hw ↦ Classical.choose (mem_radicalLattice_iff.mp hw)) (fun _ ↦ 0) := by rfl

/-- The supremum norm $M(w) = \max_{f \in P_\xi^*} |c_f|$ of the coefficients of $w$. -/
noncomputable def coeffSupNorm (ξ d : ℕ) (w : ℝ) : ℕ :=
  Finset.univ.sup (fun f ↦ (coeffOf ξ d w f).natAbs)

/-- Definitional equality for `coeffSupNorm`. -/
theorem coeffSupNorm_def (ξ d : ℕ) (w : ℝ) :
    coeffSupNorm ξ d w = Finset.univ.sup (fun f ↦ (coeffOf ξ d w f).natAbs) := by rfl

/-- Reconstruction of any $w \in S_\xi$ from its canonical coefficients `coeffOf`. -/
theorem radicalEval_coeffOf {ξ d : ℕ} {w : ℝ} (hw : w ∈ radicalLattice ξ d) :
    radicalEval ξ d (coeffOf ξ d w) = w := by
  rw [coeffOf_def, dite_eq_left hw]
  exact Classical.choose_spec (mem_radicalLattice_iff.mp hw)

/-- Coefficient extraction recovers $c$ on `radicalEval ξ d c` for $d \ge 2$. -/
theorem coeffOf_radicalEval {ξ d : ℕ} (hd : 2 ≤ d) (c : primePowerSetPos ξ d → ℤ) :
    coeffOf ξ d (radicalEval ξ d c) = c :=
  radicalEval_injective hd (radicalEval_coeffOf ⟨c, rfl⟩)

/-- Supremum norm $M(\sum_{f \in P_\xi^*} c_f \sqrt[d]{f}) = \max_{f \in P_\xi^*} |c_f|$. -/
theorem coeffSupNorm_radicalEval {ξ d : ℕ} (hd : 2 ≤ d) (c : primePowerSetPos ξ d → ℤ) :
    coeffSupNorm ξ d (radicalEval ξ d c) = Finset.univ.sup (fun f ↦ (c f).natAbs) := by
  rw [coeffSupNorm_def, coeffOf_radicalEval hd]

/-- Componentwise bound $|c_f| \le M(w)$ for `coeffOf` and `coeffSupNorm`. -/
theorem natAbs_coeffOf_le_coeffSupNorm {ξ d : ℕ} (w : ℝ) (f : primePowerSetPos ξ d) :
    (coeffOf ξ d w f).natAbs ≤ coeffSupNorm ξ d w := by
  rw [coeffSupNorm_def]
  exact Finset.le_sup (f := fun f ↦ (coeffOf ξ d w f).natAbs) (Finset.mem_univ f)

/-- Every nonzero element $w \in S_\xi^*$ has $M(w) \ge 1$. -/
theorem one_le_coeffSupNorm {ξ d : ℕ} {w : ℝ}
    (hw : w ∈ radicalLatticeNonzero ξ d) : 1 ≤ coeffSupNorm ξ d w := by
  classical
  rcases mem_radicalLatticeNonzero_iff.mp hw with ⟨hw_lat, hw_ne⟩
  by_contra hlt
  have h0 : coeffSupNorm ξ d w = 0 := by omega
  have hall : ∀ f : primePowerSetPos ξ d, coeffOf ξ d w f = 0 := fun f ↦ by
    have hle : (coeffOf ξ d w f).natAbs ≤ 0 := h0 ▸ natAbs_coeffOf_le_coeffSupNorm w f
    exact Int.natAbs_eq_zero.mp (Nat.le_zero.mp hle)
  have hc0 : coeffOf ξ d w = 0 := funext hall
  have hw0 : w = 0 := by
    calc
      w = radicalEval ξ d (coeffOf ξ d w) := (radicalEval_coeffOf hw_lat).symm
      _ = radicalEval ξ d 0 := by rw [hc0]
      _ = 0 := radicalEval_zero ξ d
  exact hw_ne hw0

/-! ### Galois extension $\mathbb{Q}(\zeta_d, \sqrt[d]{p_1}, \dots, \sqrt[d]{p_\xi})/\mathbb{Q}$ -/

/-- The complex $d$-th root of unity $\zeta_d = \exp(2\pi i / d)$. -/
noncomputable def zetaCpx (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))

/-- The positive real $d$-th root of $p_j$ embedded in $\mathbb{C}$. -/
noncomputable def primeRootCpx (d j : ℕ) : ℂ :=
  (((nthPrime j : ℝ) ^ ((1 : ℝ) / (d : ℝ)) : ℝ) : ℂ)

private lemma primeRootCpx_pow {d j : ℕ} (hd : 1 ≤ d) :
    (primeRootCpx d j) ^ d = (nthPrime j : ℂ) := by
  rw [primeRootCpx, ← Complex.ofReal_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)),
    Real.rpow_one, Complex.ofReal_natCast]

private lemma primeRootCpx_ne_zero {d j : ℕ} (hj : 1 ≤ j) : primeRootCpx d j ≠ 0 := by
  rw [primeRootCpx, Complex.ofReal_ne_zero]
  exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (nthPrime_prime hj).pos) _).ne'

/-- The field $\mathbb{Q}(\zeta_d, \sqrt[d]{p_1}, \dots, \sqrt[d]{p_\xi}) \subseteq \mathbb{C}$. -/
noncomputable def cyclotomicRadicalField (ξ d : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    ({zetaCpx d} ∪ Set.range fun j : Fin ξ ↦ primeRootCpx d (j.1 + 1))

/-- Definitional equality for `cyclotomicRadicalField`. -/
theorem cyclotomicRadicalField_def (ξ d : ℕ) :
    cyclotomicRadicalField ξ d =
      IntermediateField.adjoin ℚ
        ({zetaCpx d} ∪ Set.range fun j : Fin ξ ↦ primeRootCpx d (j.1 + 1)) := by rfl

private lemma zetaCpx_mem_cyclotomicRadicalField (ξ d : ℕ) :
    zetaCpx d ∈ cyclotomicRadicalField ξ d :=
  IntermediateField.subset_adjoin ℚ _ (Set.mem_union_left _ (Set.mem_singleton _))

private lemma primeRootCpx_mem_cyclotomicRadicalField {ξ d : ℕ} (j : Fin ξ) :
    primeRootCpx d (j.1 + 1) ∈ cyclotomicRadicalField ξ d :=
  IntermediateField.subset_adjoin ℚ _ (Set.mem_union_right _ ⟨j, rfl⟩)

private lemma rpow_mem_cyclotomicRadicalField {ξ d f : ℕ}
    (hf : f ∈ primePowerSet ξ d) :
    (((f : ℝ) ^ ((1 : ℝ) / (d : ℝ)) : ℝ) : ℂ) ∈ cyclotomicRadicalField ξ d := by
  rcases mem_primePowerSet_iff.mp hf with ⟨a, _, rfl⟩
  have hrpow : ((∏ j : Fin ξ, nthPrime (j.1 + 1) ^ a j : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) =
      ∏ j : Fin ξ, ((nthPrime (j.1 + 1) : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ a j := by
    rw [prod_nthPrime_rpow_eq]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hp : (0 : ℝ) ≤ nthPrime (j.1 + 1) := Nat.cast_nonneg _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp, one_div, mul_comm, ← div_eq_mul_inv]
  rw [hrpow, Complex.ofReal_prod]
  refine prod_mem fun j _ ↦ ?_
  rw [Complex.ofReal_pow]
  exact pow_mem (primeRootCpx_mem_cyclotomicRadicalField j) (a j)

private noncomputable def splittingPoly (ξ d : ℕ) : Polynomial ℚ :=
  (Polynomial.X ^ d - 1) * ∏ j : Fin ξ, (Polynomial.X ^ d - Polynomial.C (nthPrime (j.1 + 1) : ℚ))

private lemma splittingPoly_ne_zero {ξ d : ℕ} (hd : 1 ≤ d) : splittingPoly ξ d ≠ 0 := by
  refine mul_ne_zero (Polynomial.X_pow_sub_C_ne_zero (by omega) 1) ?_
  rw [Finset.prod_ne_zero_iff]
  intro j _
  exact Polynomial.X_pow_sub_C_ne_zero (by omega) _

private lemma splittingPoly_splits {ξ d : ℕ} (hd : 1 ≤ d) :
    (splittingPoly ξ d).map (algebraMap ℚ (cyclotomicRadicalField ξ d)) |>.Splits := by
  rw [splittingPoly, Polynomial.map_mul, Polynomial.map_prod]
  refine Polynomial.Splits.mul ?_ (Polynomial.Splits.prod fun j _ ↦ ?_)
  · let ζ : cyclotomicRadicalField ξ d := ⟨zetaCpx d, zetaCpx_mem_cyclotomicRadicalField ξ d⟩
    have hζ : IsPrimitiveRoot ζ d := by
      have hζC : IsPrimitiveRoot (zetaCpx d) d := Complex.isPrimitiveRoot_exp d (by omega)
      exact hζC.of_map_of_injective (f := (cyclotomicRadicalField ξ d).val.toRingHom)
        Subtype.val_injective
    have hpow : (1 : cyclotomicRadicalField ξ d) ^ d = 1 := one_pow d
    simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_one] using
      X_pow_sub_C_splits_of_isPrimitiveRoot hζ hpow
  · let ζ : cyclotomicRadicalField ξ d := ⟨zetaCpx d, zetaCpx_mem_cyclotomicRadicalField ξ d⟩
    have hζ : IsPrimitiveRoot ζ d := by
      have hζC : IsPrimitiveRoot (zetaCpx d) d := Complex.isPrimitiveRoot_exp d (by omega)
      exact hζC.of_map_of_injective (f := (cyclotomicRadicalField ξ d).val.toRingHom)
        Subtype.val_injective
    let α : cyclotomicRadicalField ξ d :=
      ⟨primeRootCpx d (j.1 + 1), primeRootCpx_mem_cyclotomicRadicalField j⟩
    have hpow : α ^ d = algebraMap ℚ (cyclotomicRadicalField ξ d) (nthPrime (j.1 + 1) : ℚ) := by
      apply Subtype.ext
      simpa [α] using primeRootCpx_pow (j := j.1 + 1) hd
    simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C] using
      X_pow_sub_C_splits_of_isPrimitiveRoot hζ hpow

private lemma isSplittingField_cyclotomicRadicalField {ξ d : ℕ} (hd : 1 ≤ d) :
    (splittingPoly ξ d).IsSplittingField ℚ (cyclotomicRadicalField ξ d) := by
  rw [IntermediateField.isSplittingField_iff]
  refine ⟨splittingPoly_splits hd, le_antisymm ?_ ?_⟩
  · rw [cyclotomicRadicalField_def, IntermediateField.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | ⟨j, rfl⟩
    · refine IntermediateField.subset_adjoin ℚ _ ?_
      rw [Polynomial.mem_rootSet_of_ne (splittingPoly_ne_zero hd), splittingPoly, map_mul,
        map_sub, map_pow, map_one, Polynomial.aeval_X]
      have hζpow : (zetaCpx d) ^ d = 1 :=
        (Complex.isPrimitiveRoot_exp d (by omega)).pow_eq_one
      rw [hζpow, sub_self, zero_mul]
    · refine IntermediateField.subset_adjoin ℚ _ ?_
      rw [Polynomial.mem_rootSet_of_ne (splittingPoly_ne_zero hd), splittingPoly, map_mul,
        map_prod]
      have hj0 : Polynomial.aeval (primeRootCpx d (j.1 + 1))
          (Polynomial.X ^ d - Polynomial.C (nthPrime (j.1 + 1) : ℚ)) = 0 := by
        rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        change primeRootCpx d (j.1 + 1) ^ d - (nthPrime (j.1 + 1) : ℂ) = 0
        rw [primeRootCpx_pow hd, sub_self]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hj0, mul_zero]
  · rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rw [Polynomial.mem_rootSet_of_ne (splittingPoly_ne_zero hd), splittingPoly, map_mul,
      mul_eq_zero] at hz
    rcases hz with h1 | h2
    · rw [map_sub, map_pow, map_one, Polynomial.aeval_X, sub_eq_zero] at h1
      have hζ : IsPrimitiveRoot (zetaCpx d) d := Complex.isPrimitiveRoot_exp d (by omega)
      have : NeZero d := ⟨by omega⟩
      obtain ⟨k, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one h1
      exact pow_mem (zetaCpx_mem_cyclotomicRadicalField ξ d) k
    · rw [map_prod, Finset.prod_eq_zero_iff] at h2
      rcases h2 with ⟨j, _, hj⟩
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hj
      have hα_ne : primeRootCpx d (j.1 + 1) ≠ 0 :=
        primeRootCpx_ne_zero (Nat.le_add_left 1 j.1)
      have hdiv : (z / primeRootCpx d (j.1 + 1)) ^ d = 1 := by
        have hj' : z ^ d = (nthPrime (j.1 + 1) : ℂ) := by simpa using hj
        rw [div_pow, hj', ← primeRootCpx_pow hd, div_self (pow_ne_zero d hα_ne)]
      have hζ : IsPrimitiveRoot (zetaCpx d) d := Complex.isPrimitiveRoot_exp d (by omega)
      have : NeZero d := ⟨by omega⟩
      obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hdiv
      have hz_eq : z = (zetaCpx d) ^ k * primeRootCpx d (j.1 + 1) :=
        (eq_div_iff hα_ne).mp hk |>.symm
      rw [hz_eq]
      exact mul_mem (pow_mem (zetaCpx_mem_cyclotomicRadicalField ξ d) k)
        (primeRootCpx_mem_cyclotomicRadicalField j)

/-- The field $\mathbb{Q}(\zeta_d, \sqrt[d]{p_1}, \dots, \sqrt[d]{p_\xi}) / \mathbb{Q}$ is a
Galois extension for every $d \ge 2$. -/
theorem isGalois_cyclotomicRadicalField {ξ d : ℕ} (hd : 2 ≤ d) :
    IsGalois ℚ (cyclotomicRadicalField ξ d) := by
  have : (splittingPoly ξ d).IsSplittingField ℚ (cyclotomicRadicalField ξ d) :=
    isSplittingField_cyclotomicRadicalField (by omega)
  have : FiniteDimensional ℚ (cyclotomicRadicalField ξ d) :=
    Polynomial.IsSplittingField.finiteDimensional (cyclotomicRadicalField ξ d) (splittingPoly ξ d)
  have : Normal ℚ (cyclotomicRadicalField ξ d) :=
    Normal.of_isSplittingField (splittingPoly ξ d)
  exact IsGalois.mk

/-! ### Diophantine lower bound on $S_\xi^*$ -/

private lemma finrank_realSubfield_le {ξ d : ℕ} (hd : 2 ≤ d) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ
      (Set.range fun j : Fin ξ ↦ primeRootCpx d (j.1 + 1))) ≤ d ^ ξ := by
  classical
  have hstep : ∀ k : ℕ, k ≤ ξ →
      Module.finrank ℚ (IntermediateField.adjoin ℚ
        (((Finset.range k).image (fun j ↦ primeRootCpx d (j + 1)) : Finset ℂ) : Set ℂ)) ≤
        d ^ k := by
    intro k _
    induction k with
    | zero =>
      have h0 : (((Finset.range 0).image (fun j ↦ primeRootCpx d (j + 1)) : Finset ℂ) : Set ℂ) =
          ∅ := by simp
      rw [h0, IntermediateField.adjoin_empty, IntermediateField.finrank_bot, pow_zero]
    | succ k ih =>
      have ihk := ih (by omega)
      let S_k : Set ℂ := ((Finset.range k).image (fun j ↦ primeRootCpx d (j + 1)) : Finset ℂ)
      let F_k := IntermediateField.adjoin ℚ S_k
      let S_succ : Set ℂ :=
        ((Finset.range (k + 1)).image (fun j ↦ primeRootCpx d (j + 1)) : Finset ℂ)
      let F_succ := IntermediateField.adjoin ℚ S_succ
      have hS_succ : S_succ = insert (primeRootCpx d (k + 1)) S_k := by
        ext z
        simp only [S_succ, S_k, Finset.mem_coe, Finset.mem_image, Finset.mem_range,
          Set.mem_insert_iff]
        constructor
        · rintro ⟨j, hj, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact Or.inr ⟨j, hlt, rfl⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨k, Nat.lt_succ_self k, rfl⟩
          · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      have h_int : IsIntegral F_k (primeRootCpx d (k + 1)) := by
        refine ⟨Polynomial.X ^ d - Polynomial.C ((nthPrime (k + 1) : ℚ) : F_k),
          Polynomial.monic_X_pow_sub_C _ (by omega), ?_⟩
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
        change primeRootCpx d (k + 1) ^ d - (nthPrime (k + 1) : ℂ) = 0
        rw [primeRootCpx_pow (by omega), sub_self]
      have h_adjoin_eq : (IntermediateField.adjoin F_k {primeRootCpx d (k + 1)}).restrictScalars ℚ =
          F_succ := by
        rw [IntermediateField.restrictScalars_adjoin_eq_sup,
          show F_succ = IntermediateField.adjoin ℚ S_succ from rfl, hS_succ,
          ← Set.union_singleton, IntermediateField.adjoin_union, sup_comm]
      have hrel_le : Module.finrank F_k (IntermediateField.adjoin F_k {primeRootCpx d (k + 1)}) ≤
          d := by
        rw [IntermediateField.adjoin.finrank h_int]
        have hroot : Polynomial.aeval (primeRootCpx d (k + 1))
            (Polynomial.X ^ d - Polynomial.C ((nthPrime (k + 1) : ℚ) : F_k)) = 0 := by
          rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
          change primeRootCpx d (k + 1) ^ d - (nthPrime (k + 1) : ℂ) = 0
          rw [primeRootCpx_pow (by omega), sub_self]
        have hdvd := minpoly.dvd F_k (primeRootCpx d (k + 1)) hroot
        have hne : (Polynomial.X ^ d - Polynomial.C ((nthPrime (k + 1) : ℚ) : F_k)) ≠ 0 :=
          Polynomial.X_pow_sub_C_ne_zero (by omega) _
        have hle := Polynomial.natDegree_le_of_dvd hdvd hne
        rwa [Polynomial.natDegree_X_pow_sub_C] at hle
      have : FiniteDimensional F_k (IntermediateField.adjoin F_k {primeRootCpx d (k + 1)}) :=
        IntermediateField.adjoin.finiteDimensional h_int
      have htower := Module.finrank_mul_finrank ℚ F_k
        (IntermediateField.adjoin F_k {primeRootCpx d (k + 1)})
      have hfin_eq : Module.finrank ℚ F_succ =
          Module.finrank ℚ (IntermediateField.adjoin F_k {primeRootCpx d (k + 1)}) :=
        (IntermediateField.equivOfEq h_adjoin_eq).symm.toLinearEquiv.finrank_eq
      rw [hfin_eq, ← htower, pow_succ]
      exact Nat.mul_le_mul ihk hrel_le
  have hK_eq : IntermediateField.adjoin ℚ (Set.range fun j : Fin ξ ↦ primeRootCpx d (j.1 + 1)) =
      IntermediateField.adjoin ℚ
        (((Finset.range ξ).image (fun j ↦ primeRootCpx d (j + 1)) : Finset ℂ) : Set ℂ) := by
    congr 1
    ext z
    simp only [Set.mem_range, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.1, j.2, hj⟩, fun ⟨j, hj, h⟩ ↦ ⟨⟨j, hj⟩, h⟩⟩
  rw [hK_eq]
  exact hstep ξ le_rfl

private lemma isIntegral_int_rpow {f d : ℕ} (hd : 1 ≤ d) :
    IsIntegral ℤ (((f : ℝ) ^ ((1 : ℝ) / (d : ℝ)) : ℝ) : ℂ) := by
  refine ⟨Polynomial.X ^ d - Polynomial.C (f : ℤ), Polynomial.monic_X_pow_sub_C _ (by omega), ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, ← Complex.ofReal_pow,
    ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  simp

private lemma gal_action_primeRootCpx {ξ d : ℕ} (hd : 2 ≤ d)
    (σ : (cyclotomicRadicalField ξ d) ≃ₐ[ℚ] (cyclotomicRadicalField ξ d)) (j : Fin ξ) :
    ∃ k : ℕ, (σ ⟨primeRootCpx d (j.1 + 1), primeRootCpx_mem_cyclotomicRadicalField j⟩ : ℂ) =
      (zetaCpx d) ^ k * primeRootCpx d (j.1 + 1) := by
  let α : cyclotomicRadicalField ξ d :=
    ⟨primeRootCpx d (j.1 + 1), primeRootCpx_mem_cyclotomicRadicalField j⟩
  have hα_pow : (σ α) ^ d = α ^ d := by
    rw [← map_pow]
    have hpow_rat : α ^ d = algebraMap ℚ (cyclotomicRadicalField ξ d) (nthPrime (j.1 + 1) : ℚ) := by
      apply Subtype.ext
      simpa [α] using primeRootCpx_pow (j := j.1 + 1) (by omega)
    rw [hpow_rat, AlgEquiv.commutes]
  have hα_ne : (α : ℂ) ≠ 0 := primeRootCpx_ne_zero (Nat.le_add_left 1 j.1)
  have hdiv_pow : ((σ α : ℂ) / (α : ℂ)) ^ d = 1 := by
    have hpow_cpx : (σ α : ℂ) ^ d = (α : ℂ) ^ d := congrArg Subtype.val hα_pow
    rw [div_pow, hpow_cpx, div_self (pow_ne_zero d hα_ne)]
  have hζ : IsPrimitiveRoot (zetaCpx d) d := Complex.isPrimitiveRoot_exp d (by omega)
  have : NeZero d := ⟨by omega⟩
  obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hdiv_pow
  exact ⟨k, (eq_div_iff hα_ne).mp hk |>.symm⟩

private lemma norm_zetaCpx (d : ℕ) : ‖zetaCpx d‖ = 1 := by
  rw [zetaCpx, show (2 * Real.pi * Complex.I / (d : ℂ)) =
    ((2 * Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_gal_rpow_eq {ξ d : ℕ} (hd : 2 ≤ d)
    (σ : (cyclotomicRadicalField ξ d) ≃ₐ[ℚ] (cyclotomicRadicalField ξ d)) {f : ℕ}
    (hf : f ∈ primePowerSet ξ d) :
    ‖(σ ⟨(((f : ℝ) ^ ((1 : ℝ) / (d : ℝ)) : ℝ) : ℂ), rpow_mem_cyclotomicRadicalField hf⟩ :
      ℂ)‖ = ((f : ℝ) ^ ((1 : ℝ) / (d : ℝ))) := by
  rcases mem_primePowerSet_iff.mp hf with ⟨a, _, ha_eq⟩
  have hrpow : (((f : ℝ) ^ ((1 : ℝ) / (d : ℝ)) : ℝ) : ℂ) =
      ∏ j : Fin ξ, (primeRootCpx d (j.1 + 1)) ^ a j := by
    rw [← ha_eq, prod_nthPrime_rpow_eq]
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hp : (0 : ℝ) ≤ (nthPrime (j.1 + 1) : ℝ) := Nat.cast_nonneg _
    rw [primeRootCpx, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp,
      one_div, mul_comm, ← div_eq_mul_inv]
  let x : cyclotomicRadicalField ξ d :=
    ⟨(((f : ℝ) ^ ((1 : ℝ) / (d : ℝ)) : ℝ) : ℂ), rpow_mem_cyclotomicRadicalField hf⟩
  let prod_α : cyclotomicRadicalField ξ d :=
    ∏ j : Fin ξ, ⟨primeRootCpx d (j.1 + 1), primeRootCpx_mem_cyclotomicRadicalField j⟩ ^ a j
  have hx_eq : x = prod_α := by
    apply Subtype.ext
    simpa [x, prod_α] using hrpow
  have hx_coe : (σ x : ℂ) =
      ∏ j : Fin ξ,
        (σ ⟨primeRootCpx d (j.1 + 1), primeRootCpx_mem_cyclotomicRadicalField j⟩ : ℂ) ^ a j := by
    rw [hx_eq, map_prod]
    push_cast [prod_α]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_pow]
    rfl
  change ‖(σ x : ℂ)‖ = _
  rw [hx_coe, Complex.norm_prod]
  have hprod_val : (∏ j : Fin ξ,
      ‖(σ ⟨primeRootCpx d (j.1 + 1), primeRootCpx_mem_cyclotomicRadicalField j⟩ : ℂ) ^ a j‖) =
      ∏ j : Fin ξ, (nthPrime (j.1 + 1) : ℝ) ^ ((a j : ℝ) / (d : ℝ)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Complex.norm_pow]
    obtain ⟨k, hk⟩ := gal_action_primeRootCpx hd σ j
    rw [hk, Complex.norm_mul, Complex.norm_pow, norm_zetaCpx, one_pow, one_mul, primeRootCpx,
      Complex.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div, mul_comm,
      ← div_eq_mul_inv]
  rw [hprod_val, ← prod_nthPrime_rpow_eq, ha_eq]

/-- For $\xi \ge 1$ and $d \ge 2$, there exists $A > 0$ such that
$\|w\| \ge A \cdot M(w)^{-d^\xi + 1}$ for every nonzero $w \in S_\xi^*$. -/
theorem exists_pos_mul_rpow_le_distInt_radicalLatticeNonzero {ξ d : ℕ} (hξ : 1 ≤ ξ) (hd : 2 ≤ d) :
    ∃ A > 0, ∀ w ∈ radicalLatticeNonzero ξ d,
      A * (coeffSupNorm ξ d w : ℝ) ^ (1 - (d ^ ξ : ℝ)) ≤ Real.distInt w := by
  classical
  have hPne := primePowerSetPos_nonempty hξ hd
  let K := cyclotomicRadicalField ξ d
  let L := IntermediateField.adjoin ℚ (Set.range fun j : Fin ξ ↦ primeRootCpx d (j.1 + 1))
  have : IsGalois ℚ K := isGalois_cyclotomicRadicalField hd
  have hL_le_K : L ≤ K := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact primeRootCpx_mem_cyclotomicRadicalField j
  have hL_fin : Module.finrank ℚ L ≤ d ^ ξ := finrank_realSubfield_le hd
  let F_rad : ℕ → ℝ := fun f ↦ (f : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  let B0 : ℝ := ∑ f : primePowerSetPos ξ d, F_rad f.1
  let B : ℝ := 2 * B0 + 1
  have hB0_pos : 0 < B0 := by
    rcases hPne with ⟨f₀, hf₀⟩
    have hf₀_pos : 0 < F_rad f₀ := Real.rpow_pos_of_pos (by
      have := (mem_primePowerSetPos_iff.mp hf₀).1
      rcases mem_primePowerSet_iff.mp this with ⟨a, _, rfl⟩
      exact Nat.cast_pos.mpr (Finset.prod_pos fun j _ ↦
        pow_pos (nthPrime_prime (Nat.le_add_left 1 j.1)).pos _)) _
    have hle : F_rad f₀ ≤ B0 :=
      Finset.single_le_sum (f := fun f : primePowerSetPos ξ d ↦ F_rad f.1)
        (fun f _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (Finset.mem_univ ⟨f₀, hf₀⟩)
    exact hf₀_pos.trans_le hle
  have hB_ge_one : 1 ≤ B := by linarith
  have hB_pos : 0 < B := by linarith
  let A : ℝ := B ^ (1 - (d ^ ξ : ℝ))
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hB_pos _
  refine ⟨A, hA_pos, fun w hw ↦ ?_⟩
  rcases mem_radicalLatticeNonzero_iff.mp hw with ⟨hw_lat, _⟩
  let c : primePowerSetPos ξ d → ℤ := coeffOf ξ d w
  let n : ℕ := coeffSupNorm ξ d w
  have hn_pos : 1 ≤ n := one_le_coeffSupNorm hw
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_real_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
  have hw_eq : radicalEval ξ d c = w := radicalEval_coeffOf hw_lat
  let g : ℤ := round w
  let w_star : ℝ := w - (g : ℝ)
  have hdist_eq : Real.distInt w = |w_star| := Real.distInt_def w
  have hw_star_ne : w_star ≠ 0 := by
    intro h0
    have hsum : (-(g : ℚ)) • (1 : ℝ) + ∑ f : primePowerSetPos ξ d,
        ((c f : ℤ) : ℚ) • (f.1 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) = 0 := by
      have hre : w - (g : ℝ) = 0 := h0
      rw [← hw_eq, radicalEval_def] at hre
      simpa [Rat.smul_def, add_comm, sub_eq_add_neg] using hre
    have hcz := (linearIndependent_one_insert_radicalBasis ξ d hd (-(g : ℚ))
      (fun f ↦ (c f : ℚ)) hsum).2
    have hall0 : ∀ f, c f = 0 := fun f ↦ Int.cast_injective (hcz f)
    have hM0 : n = 0 := by
      dsimp [n, coeffSupNorm]
      simp [c, hall0]
    omega
  have hg_le : |(g : ℝ)| ≤ (n : ℝ) * B0 + 1 := by
    have hw_abs : |w| ≤ (n : ℝ) * B0 := by
      rw [← hw_eq, radicalEval_def]
      calc
        |∑ f : primePowerSetPos ξ d, (c f : ℝ) * F_rad f.1|
            ≤ ∑ f : primePowerSetPos ξ d, |(c f : ℝ) * F_rad f.1| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ f : primePowerSetPos ξ d, |(c f : ℝ)| * F_rad f.1 := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        _ ≤ ∑ f : primePowerSetPos ξ d, (n : ℝ) * F_rad f.1 := by
          refine Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_right ?_
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          have hcf : (c f).natAbs ≤ n := natAbs_coeffOf_le_coeffSupNorm w f
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          exact Nat.cast_le.mpr hcf
        _ = (n : ℝ) * B0 := by rw [← Finset.mul_sum]
    have hwg : |(g : ℝ) - w| ≤ 1 / 2 := by
      rw [abs_sub_comm]
      exact abs_sub_round w
    calc
      |(g : ℝ)| = |((g : ℝ) - w) + w| := by ring_nf
      _ ≤ |(g : ℝ) - w| + |w| := abs_add_le _ _
      _ ≤ 1 / 2 + (n : ℝ) * B0 := add_le_add hwg hw_abs
      _ ≤ (n : ℝ) * B0 + 1 := by linarith
  have hw_star_mem_L : (w_star : ℂ) ∈ L := by
    have hcpx : (w_star : ℂ) =
        (∑ f : primePowerSetPos ξ d, (c f : ℂ) * ((F_rad f.1 : ℝ) : ℂ)) - (g : ℂ) := by
      rw [show w_star = w - (g : ℝ) from rfl, ← hw_eq, radicalEval_def]
      push_cast
      rfl
    rw [hcpx]
    refine sub_mem (sum_mem fun f _ ↦ mul_mem (intCast_mem L _) ?_) (intCast_mem L g)
    rcases mem_primePowerSet_iff.mp (mem_primePowerSetPos_iff.mp f.2).1 with ⟨a, _, ha_eq⟩
    have hrpow : ((F_rad f.1 : ℝ) : ℂ) = ∏ j : Fin ξ, (primeRootCpx d (j.1 + 1)) ^ a j := by
      dsimp [F_rad]
      rw [← ha_eq, prod_nthPrime_rpow_eq, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hp : (0 : ℝ) ≤ (nthPrime (j.1 + 1) : ℝ) := Nat.cast_nonneg _
      rw [primeRootCpx, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp,
        one_div, mul_comm, ← div_eq_mul_inv]
    rw [hrpow]
    exact prod_mem fun j _ ↦ pow_mem (IntermediateField.subset_adjoin ℚ _
      (Set.mem_range_self j)) (a j)
  let w_L : L := ⟨(w_star : ℂ), hw_star_mem_L⟩
  let w_K : K := ⟨(w_star : ℂ), hL_le_K hw_star_mem_L⟩
  have hw_K_ne : w_K ≠ 0 := by
    intro h0
    exact hw_star_ne (Complex.ofReal_inj.mp (congrArg Subtype.val h0))
  have hw_intZ : IsIntegral ℤ w_K := by
    have h_alg_eq : (w_K : ℂ) =
        (∑ f : primePowerSetPos ξ d, (c f : ℂ) * ((F_rad f.1 : ℝ) : ℂ)) - (g : ℂ) := by
      change (w_star : ℂ) = _
      rw [show w_star = w - (g : ℝ) from rfl, ← hw_eq, radicalEval_def]
      push_cast
      rfl
    have hcpx_int : IsIntegral ℤ (w_K : ℂ) := by
      rw [h_alg_eq]
      refine IsIntegral.sub (IsIntegral.sum _ fun f _ ↦ ?_) (isIntegral_intCast g)
      exact IsIntegral.mul (isIntegral_intCast _) (isIntegral_int_rpow (by omega))
    exact (isIntegral_algHom_iff (K.val.restrictScalars ℤ) Subtype.val_injective).mp hcpx_int
  have hw_intQ : IsIntegral ℚ w_K := hw_intZ.tower_top
  let Q : Polynomial ℚ := minpoly ℚ w_K
  let Q_Z : Polynomial ℤ := minpoly ℤ w_K
  have hQ_eq : Q = Q_Z.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hw_intZ
  have hQ0_int_ne : Q_Z.coeff 0 ≠ 0 := by
    intro h0
    have hQ0 : Q.coeff 0 = 0 := by
      rw [hQ_eq, Polynomial.coeff_map, h0, map_zero]
    exact minpoly.coeff_zero_ne_zero hw_intQ hw_K_ne hQ0
  have hQ0_ge : (1 : ℝ) ≤ |(Q.coeff 0 : ℝ)| := by
    rw [hQ_eq, Polynomial.coeff_map]
    change (1 : ℝ) ≤ |((Q_Z.coeff 0 : ℤ) : ℝ)|
    rw [← Int.cast_abs, ← Int.cast_one]
    exact Int.cast_le.mpr (Int.one_le_abs hQ0_int_ne)
  have hQ_min_eq : Q = minpoly ℚ w_L := by
    have hK : minpoly ℚ (w_K : ℂ) = minpoly ℚ w_K :=
      minpoly.algHom_eq K.val Subtype.val_injective w_K
    have hL : minpoly ℚ (w_L : ℂ) = minpoly ℚ w_L :=
      minpoly.algHom_eq L.val Subtype.val_injective w_L
    exact hK.symm.trans hL
  have hdeg_le : Q.natDegree ≤ d ^ ξ := by
    rw [hQ_min_eq]
    have : Polynomial.IsSplittingField ℚ K (splittingPoly ξ d) :=
      isSplittingField_cyclotomicRadicalField (by omega)
    have : FiniteDimensional ℚ K :=
      Polynomial.IsSplittingField.finiteDimensional K (splittingPoly ξ d)
    have : FiniteDimensional ℚ L := FiniteDimensional.of_injective
      (IntermediateField.inclusion hL_le_K).toLinearMap
      (IntermediateField.inclusion hL_le_K).injective
    exact (minpoly.natDegree_le w_L).trans hL_fin
  have hdeg_pos : 0 < Q.natDegree := minpoly.natDegree_pos hw_intQ
  have hQ_splits : (Q.map (algebraMap ℚ K)).Splits := IsGalois.splits ℚ w_K
  have hQ0_roots : (Q.coeff 0 : ℂ) =
      (-1 : ℂ) ^ Q.natDegree *
        (((Q.map (algebraMap ℚ K)).roots.map (fun r : K ↦ (r : ℂ))).prod) := by
    have h0 := hQ_splits.coeff_zero_eq_prod_roots_of_monic
      ((minpoly.monic hw_intQ).map (algebraMap ℚ K))
    rw [Polynomial.coeff_map, Polynomial.natDegree_map] at h0
    have h0' := congrArg (fun x : K ↦ (x : ℂ)) h0
    push_cast at h0'
    simpa [Multiset.prod_hom _ K.val.toRingHom] using h0'
  have hroot_mem_w : w_K ∈ (Q.map (algebraMap ℚ K)).roots := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hw_intQ)),
      Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval ℚ w_K
  obtain ⟨m_rest, hm_rest⟩ := Multiset.exists_cons_of_mem hroot_mem_w
  have hm_card : m_rest.card = Q.natDegree - 1 := by
    have hcard := congrArg Multiset.card hm_rest
    rw [Multiset.card_cons, ← hQ_splits.natDegree_eq_card_roots, Polynomial.natDegree_map] at hcard
    omega
  have hm_bound : ∀ r ∈ m_rest, ‖(r : ℂ)‖ ≤ (n : ℝ) * B := by
    intro r hr
    have hr_roots : r ∈ (Q.map (algebraMap ℚ K)).roots := hm_rest ▸ Multiset.mem_cons_of_mem hr
    have hr_eval : Polynomial.aeval r Q = 0 := by
      have := (Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hw_intQ))).mp hr_roots
      rwa [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at this
    have hconj : IsConjRoot ℚ w_K r := isConjRoot_of_aeval_eq_zero hw_intQ hr_eval
    obtain ⟨σ, hσ⟩ := hconj.exists_algEquiv
    have hr_eq : r = σ.symm w_K := by
      apply_fun σ
      rw [AlgEquiv.apply_symm_apply, hσ]
    have hσ_val : (σ.symm w_K : ℂ) =
        (∑ f : primePowerSetPos ξ d, (c f : ℂ) *
          (σ.symm ⟨((F_rad f.1 : ℝ) : ℂ),
            rpow_mem_cyclotomicRadicalField (mem_primePowerSetPos_iff.mp f.2).1⟩ : ℂ)) -
        (g : ℂ) := by
      have hw_K_eq : w_K =
          (∑ f : primePowerSetPos ξ d, (c f : K) *
            ⟨((F_rad f.1 : ℝ) : ℂ),
              rpow_mem_cyclotomicRadicalField (mem_primePowerSetPos_iff.mp f.2).1⟩) -
          (g : K) := by
        apply Subtype.ext
        push_cast
        change (w_star : ℂ) = _
        rw [show w_star = w - (g : ℝ) from rfl, ← hw_eq, radicalEval_def]
        push_cast
        rfl
      rw [hw_K_eq, map_sub, map_sum, map_intCast]
      have hterm : ∀ f : primePowerSetPos ξ d,
          σ.symm ((c f : K) * ⟨((F_rad f.1 : ℝ) : ℂ),
            rpow_mem_cyclotomicRadicalField (mem_primePowerSetPos_iff.mp f.2).1⟩) =
          (c f : K) * σ.symm ⟨((F_rad f.1 : ℝ) : ℂ),
            rpow_mem_cyclotomicRadicalField (mem_primePowerSetPos_iff.mp f.2).1⟩ := fun f ↦ by
        rw [map_mul, map_intCast]
      simp_rw [hterm]
      push_cast
      rfl
    rw [hr_eq, hσ_val]
    calc
      ‖(∑ f : primePowerSetPos ξ d, (c f : ℂ) *
          (σ.symm ⟨((F_rad f.1 : ℝ) : ℂ),
            rpow_mem_cyclotomicRadicalField (mem_primePowerSetPos_iff.mp f.2).1⟩ : ℂ)) -
          (g : ℂ)‖
          ≤ ‖∑ f : primePowerSetPos ξ d, (c f : ℂ) *
              (σ.symm ⟨((F_rad f.1 : ℝ) : ℂ),
                rpow_mem_cyclotomicRadicalField (mem_primePowerSetPos_iff.mp f.2).1⟩ : ℂ)‖ +
            ‖(g : ℂ)‖ := norm_sub_le _ _
      _ ≤ (∑ f : primePowerSetPos ξ d, ‖(c f : ℂ) *
            (σ.symm ⟨((F_rad f.1 : ℝ) : ℂ),
              rpow_mem_cyclotomicRadicalField (mem_primePowerSetPos_iff.mp f.2).1⟩ : ℂ)‖) +
            |(g : ℝ)| := by
          refine add_le_add (norm_sum_le _ _) ?_
          rw [Complex.norm_intCast]
      _ ≤ (∑ f : primePowerSetPos ξ d, (n : ℝ) * F_rad f.1) + ((n : ℝ) * B0 + 1) := by
          refine add_le_add (Finset.sum_le_sum fun f _ ↦ ?_) hg_le
          rw [Complex.norm_mul, Complex.norm_intCast,
            norm_gal_rpow_eq hd σ.symm (mem_primePowerSetPos_iff.mp f.2).1]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          have hcf : (c f).natAbs ≤ n := natAbs_coeffOf_le_coeffSupNorm w f
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          exact Nat.cast_le.mpr hcf
      _ = (n : ℝ) * B0 + ((n : ℝ) * B0 + 1) := by rw [← Finset.mul_sum]
      _ ≤ (n : ℝ) * B := by
          dsimp [B]
          nlinarith
  have hQ0_norm : |(Q.coeff 0 : ℝ)| =
      |w_star| * (m_rest.map (fun r : K ↦ ‖(r : ℂ)‖)).prod := by
    have hnorm : ‖((Q.coeff 0 : ℝ) : ℂ)‖ =
        ‖(-1 : ℂ) ^ Q.natDegree *
          (((Q.map (algebraMap ℚ K)).roots.map (fun r : K ↦ (r : ℂ))).prod)‖ := by
      simpa using congrArg norm hQ0_roots
    rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_mul, Complex.norm_pow, norm_neg,
      norm_one, one_pow, one_mul, hm_rest, Multiset.map_cons, Multiset.prod_cons,
      Complex.norm_mul] at hnorm
    have h_wstar : ‖(w_K : ℂ)‖ = |w_star| := by
      change ‖(w_star : ℂ)‖ = |w_star|
      rw [Complex.norm_real, Real.norm_eq_abs]
    have h_prod : ‖(m_rest.map (fun r : K ↦ (r : ℂ))).prod‖ =
        (m_rest.map (fun r : K ↦ ‖(r : ℂ)‖)).prod := by
      have h_gen : ∀ t : Multiset K, ‖(t.map (fun r : K ↦ (r : ℂ))).prod‖ =
          (t.map (fun r : K ↦ ‖(r : ℂ)‖)).prod := by
        intro t
        induction t using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, Complex.norm_mul, ih,
            Multiset.map_cons, Multiset.prod_cons]
      exact h_gen m_rest
    rw [h_wstar, h_prod] at hnorm
    exact hnorm
  have hm_prod_le :
      (m_rest.map (fun r : K ↦ ‖(r : ℂ)‖)).prod ≤ ((n : ℝ) * B) ^ (Q.natDegree - 1) := by
    have hm_nn : ∀ s : Multiset K, (∀ r ∈ s, ‖(r : ℂ)‖ ≤ (n : ℝ) * B) →
        (s.map (fun r : K ↦ ‖(r : ℂ)‖)).prod ≤ ((n : ℝ) * B) ^ s.card := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
        have ha : ‖(a : ℂ)‖ ≤ (n : ℝ) * B := hs a (Multiset.mem_cons_self a s)
        have hs' : (s.map (fun r : K ↦ ‖(r : ℂ)‖)).prod ≤ ((n : ℝ) * B) ^ s.card :=
          ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
        have hprod_nn : 0 ≤ (s.map (fun r : K ↦ ‖(r : ℂ)‖)).prod :=
          Multiset.prod_nonneg fun x hx ↦ by
            rcases Multiset.mem_map.mp hx with ⟨r, _, rfl⟩
            exact norm_nonneg _
        exact mul_le_mul ha hs' hprod_nn (by positivity)
    simpa [hm_card] using hm_nn m_rest hm_bound
  have h_prod_ge_one : (1 : ℝ) ≤ |w_star| * ((n : ℝ) * B) ^ (Q.natDegree - 1) := by
    calc
      (1 : ℝ) ≤ |(Q.coeff 0 : ℝ)| := hQ0_ge
      _ = |w_star| * (m_rest.map (fun r : K ↦ ‖(r : ℂ)‖)).prod := hQ0_norm
      _ ≤ |w_star| * ((n : ℝ) * B) ^ (Q.natDegree - 1) :=
        mul_le_mul_of_nonneg_left hm_prod_le (abs_nonneg _)
  have hpow_le : ((n : ℝ) * B) ^ (Q.natDegree - 1) ≤ ((n : ℝ) * B) ^ (d ^ ξ - 1) :=
    pow_le_pow_right₀ (by nlinarith) (Nat.sub_le_sub_right hdeg_le 1)
  have h_final_ge : (1 : ℝ) ≤ |w_star| * ((n : ℝ) * B) ^ (d ^ ξ - 1) :=
    h_prod_ge_one.trans (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _))
  have hd_xi_pos : 1 ≤ d ^ ξ := Nat.one_le_pow ξ d (by omega)
  have hexp_eq : ((d ^ ξ - 1 : ℕ) : ℝ) = ((d : ℝ) ^ ξ - 1) := by
    rw [Nat.cast_sub hd_xi_pos, Nat.cast_one, Nat.cast_pow]
  have hnB_pos : 0 < (n : ℝ) * B := mul_pos hn_real_pos hB_pos
  have hpow_rpow : (((n : ℝ) * B) ^ (d ^ ξ - 1))⁻¹ =
      A * (n : ℝ) ^ (1 - (d ^ ξ : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hnB_pos.le, hexp_eq, neg_sub,
      Real.mul_rpow hn_real_pos.le hB_pos.le, mul_comm]
  rw [hdist_eq]
  calc
    A * (n : ℝ) ^ (1 - (d ^ ξ : ℝ)) = (((n : ℝ) * B) ^ (d ^ ξ - 1))⁻¹ := hpow_rpow.symm
    _ ≤ |w_star| := by
      rw [inv_le_iff_one_le_mul₀ (pow_pos hnB_pos _)]
      simpa [mul_comm] using h_final_ge

end Papers.arxiv_2503_15789
