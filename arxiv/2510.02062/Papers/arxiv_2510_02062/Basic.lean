module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Kamiński, "Definable sets in
   Skolem arithmetic", arXiv:2510.02062 (v1), https://arxiv.org/abs/2510.02062v1. Original paper
   copyright (c) 2025 Łukasz Kamiński, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.OmegaGroup.Basic
public import PaperLib.Combinatorics.InfiniteMatching.MendelsohnDulmage
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.PNat.Prime
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
public import Mathlib.ModelTheory.Satisfiability

/-!
# Preliminaries and Skolemian Sets for Skolem Arithmetic

Formalizes the Introduction, Preliminaries, and Definable Sets definitions of Łukasz Kamiński's
*Definable sets in Skolem arithmetic* (`arXiv:2510.02062v1`, `skolem.tex`, lines 26–186):
Skolem arithmetic over `mulLanguage`, prime-power vectors and $p$-adic valuations on
$(\mathbb{N}_+)^d$ with the prime-factorization identity, coordinate projections and indicator
vectors $\mathbf{e}_i$, $\mathbf{e}_{ij}$, the bipartite matching union lemma, and skolemian /
semiskolemian sets.

## Main declarations

- `skolemTheory`, `mem_skolemTheory_iff`, `isSatisfiable_skolemTheory`,
  `isComplete_skolemTheory`: Skolem arithmetic as `mulLanguage.completeTheory ℕ+`.
- `primePowVec`, `valNat`, `valVec`, `primeSupport`, `pow_dvd_iff_le_valNat`,
  `isGreatest_valNat`, `prod_primePowVec_valVec`, `prod_primePowVec_valVec_of_subset`:
  prime powers, valuations, prime support, and vector prime factorization.
- `projVec`, `projSet`, `projAddMonoidHom`, `IsSemilinearSet.projSet`, `emptyTuple`, `topSet0`,
  `topSet0_eq_univ`, `projSet_fin_one_eq_ite`, `basisVec`, `pairVec`: projections and indicator
  vectors.
- `exists_matching_union`, `exists_matching_coversTop_coversBot`: bipartite matching union lemma.
- `skolemDef`, `skolemDefZero`, `mem_skolemDef_iff_valVec`, `mem_skolemDef_iff_valVec_all`,
  `mem_skolemDefZero_iff_ne_zero`, `mem_skolemDefZero_iff`, `skolemDef_eq_empty_of_eq_empty`,
  `skolemDef_reindex`, `IsSkolemian`, `IsSemiskolemian`: skolemian and semiskolemian sets.

## Source correspondence

Corresponds to `skolem.tex` (`arXiv:2510.02062v1`):
- Introduction (lines 26–29): `skolemTheory`, `mem_skolemTheory_iff`, `isSatisfiable_skolemTheory`,
  `isComplete_skolemTheory`.
- Preliminaries — Vectors (lines 62–133): `primePowVec`, `valNat`, `valVec`,
  `pow_dvd_iff_le_valNat`, `isGreatest_valNat`, `primeSupport`, `prod_primePowVec_valVec`,
  `prod_primePowVec_valVec_of_subset`, `projVec`, `projSet`, `projAddMonoidHom`,
  `IsSemilinearSet.projSet`, `emptyTuple`, `topSet0`, `topSet0_eq_univ`,
  `projSet_fin_one_eq_ite`, `basisVec`, `pairVec`, `pairVec_self`.
- Preliminaries — Graph matchings (`\label{lem:matching}`, lines 134–148):
  `exists_matching_union`, `exists_matching_coversTop_coversBot`.
- Definable sets (lines 156–186): `skolemDef`, `skolemDefZero`, `mem_skolemDef_iff_valVec`,
  `mem_skolemDef_iff_valVec_all`, `mem_skolemDefZero_iff_ne_zero`, `mem_skolemDefZero_iff`,
  `skolemDef_eq_empty_of_eq_empty`, `skolemDef_reindex`, `IsSkolemian`, `IsSemiskolemian`,
  `isSemiskolemian_iff_nonempty_iUnion`.

## Formalization Notes

- In `skolem.tex` (lines 29, 67–100), $\mathbb{N}$ denotes both the multiplicative domain of Skolem
  arithmetic (where $\prod_{p \in \mathbb{P}} p^{V_p(\mathbf{v})} = \mathbf{v}$ requires positive
  integers) and the exponent domain (which includes $0$). Here the multiplicative carrier is `ℕ+`
  and exponent vectors live in `Fin d → ℕ`.
-/

public section

namespace Papers.arxiv_2510_02062

open FirstOrder

/-! ## Section 1: Skolem Arithmetic -/

section SkolemTheory

/-- Function symbols of `mulLanguage`: a single binary multiplication symbol. -/
inductive MulLanguageFunc : ℕ → Type
  | mul : MulLanguageFunc 2

/-- The first-order language of multiplication `⟨MulLanguageFunc, fun _ ↦ Empty⟩`. -/
@[expose] def mulLanguage : FirstOrder.Language :=
  ⟨MulLanguageFunc, fun _ ↦ Empty⟩

/-- The binary multiplication function symbol in `mulLanguage`. -/
@[expose] def mulLanguageOp : mulLanguage.Functions 2 := MulLanguageFunc.mul

/-- Canonical `mulLanguage.Structure` on any multiplicative type `M`. -/
instance instMulLanguageStructure {M : Type*} [Mul M] : mulLanguage.Structure M where
  funMap
    | .mul, ts => ts 0 * ts 1
  RelMap r _ := Empty.elim r

@[simp] lemma mulLanguage_funMap_two {M : Type*} [Mul M] (v : Fin 2 → M) :
    FirstOrder.Language.Structure.funMap (M := M) mulLanguageOp v = v 0 * v 1 := rfl

/-- **Skolem arithmetic** ($\mathrm{Sk}$): the complete first-order theory of
$\langle \mathbb{N}_+; \cdot, = \rangle$ in `mulLanguage`. -/
def skolemTheory : FirstOrder.Language.Theory mulLanguage := mulLanguage.completeTheory ℕ+

lemma skolemTheory_def : skolemTheory = mulLanguage.completeTheory ℕ+ := by rfl

/-- A `mulLanguage`-sentence belongs to `skolemTheory` if and only if it holds in `ℕ+`. -/
@[simp, grind =] lemma mem_skolemTheory_iff (σ : mulLanguage.Sentence) :
    σ ∈ skolemTheory ↔ ℕ+ ⊨ σ := by
  rw [skolemTheory_def]; exact FirstOrder.Language.mem_completeTheory

/-- `skolemTheory` is satisfiable. -/
theorem isSatisfiable_skolemTheory : skolemTheory.IsSatisfiable := by
  rw [skolemTheory_def]; exact FirstOrder.Language.completeTheory.isSatisfiable mulLanguage ℕ+

/-- `skolemTheory` is complete. -/
theorem isComplete_skolemTheory : skolemTheory.IsComplete := by
  rw [skolemTheory_def]; exact FirstOrder.Language.completeTheory.isComplete mulLanguage ℕ+

end SkolemTheory

/-! ## Section 2: Vectors, Prime Powers, and Valuations -/

section ScalarValuations

/-- The $p$-adic valuation $V_p(N)$ of $N \in \mathbb{N}_+$, equal to the greatest $n$ with
$p^n \mid N$. -/
def valNat (p : Nat.Primes) (N : ℕ+) : ℕ := padicValNat (p : ℕ) (N : ℕ)

lemma valNat_def (p : Nat.Primes) (N : ℕ+) : valNat p N = padicValNat (p : ℕ) (N : ℕ) := by rfl

/-- Bridge expressing `valNat p N` as `(N : ℕ).factorization (p : ℕ)`. -/
lemma valNat_eq_factorization (p : Nat.Primes) (N : ℕ+) :
    valNat p N = (N : ℕ).factorization (p : ℕ) := by
  have hp : (p : ℕ).Prime := p.prop
  rw [valNat_def, Nat.padicValNat_def, Nat.factorization_def (N : ℕ) hp]

/-- Divisibility characterization of $V_p(N)$: $p^n \mid N \iff n \le V_p(N)$. -/
theorem pow_dvd_iff_le_valNat (p : Nat.Primes) (N : ℕ+) (n : ℕ) :
    p.toPNat ^ n ∣ N ↔ n ≤ valNat p N := by
  have hp : (p : ℕ).Prime := p.prop
  rw [valNat_eq_factorization, PNat.dvd_iff, PNat.pow_coe, Nat.Primes.coe_pnat_nat]
  exact hp.pow_dvd_iff_le_factorization N.ne_zero

/-- $V_p(N)$ is the greatest natural number $n$ such that $p^n \mid N$. -/
theorem isGreatest_valNat (p : Nat.Primes) (N : ℕ+) :
    IsGreatest {n : ℕ | p.toPNat ^ n ∣ N} (valNat p N) :=
  ⟨(pow_dvd_iff_le_valNat p N (valNat p N)).mpr le_rfl,
    fun n hn ↦ (pow_dvd_iff_le_valNat p N n).mp hn⟩

@[simp, grind =] lemma valNat_one (p : Nat.Primes) : valNat p 1 = 0 := by
  simp [valNat_eq_factorization]
@[simp, grind =] lemma valNat_mul (p : Nat.Primes) (a b : ℕ+) :
    valNat p (a * b) = valNat p a + valNat p b := by
  simp [valNat_eq_factorization, Nat.factorization_mul a.ne_zero b.ne_zero]
@[simp, grind =] lemma valNat_pow (p : Nat.Primes) (a : ℕ+) (k : ℕ) :
    valNat p (a ^ k) = k * valNat p a := by
  simp [valNat_eq_factorization, PNat.pow_coe]
@[simp, grind =] lemma valNat_toPNat_self (p : Nat.Primes) : valNat p p.toPNat = 1 := by
  have hp : (p : ℕ).Prime := p.prop
  simp [valNat_eq_factorization, Nat.Primes.coe_pnat_nat, hp.factorization]
@[simp, grind =] lemma valNat_toPNat_ne {p q : Nat.Primes} (h : p ≠ q) :
    valNat p q.toPNat = 0 := by
  have hq : (q : ℕ).Prime := q.prop
  have hne : (q : ℕ) ≠ (p : ℕ) := fun heq ↦ h (Nat.Primes.coe_nat_injective heq.symm)
  simp [valNat_eq_factorization, Nat.Primes.coe_pnat_nat, hq.factorization, hne]

@[simp, grind =] lemma valNat_prod {ι : Type*} (p : Nat.Primes) (s : Finset ι) (f : ι → ℕ+) :
    valNat p (∏ i ∈ s, f i) = ∑ i ∈ s, valNat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.prod_insert hat, Finset.sum_insert hat, valNat_mul, ih]

/-- Two positive integers are equal if and only if all of their prime valuations agree. -/
theorem eq_iff_forall_valNat_eq (a b : ℕ+) :
    a = b ↔ ∀ p : Nat.Primes, valNat p a = valNat p b := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ Subtype.ext ?_⟩
  apply Nat.eq_of_factorization_eq a.ne_zero b.ne_zero
  intro q
  by_cases hq : q.Prime
  · let p : Nat.Primes := ⟨q, hq⟩
    simpa only [valNat_eq_factorization] using h p
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

end ScalarValuations

section VectorValuations

variable {d : ℕ}

/-- The prime-power vector $p^{\mathbf{v}} \in (\mathbb{N}_+)^d$ with $i$-th entry $p^{v_i}$. -/
def primePowVec (p : Nat.Primes) (v : Fin d → ℕ) : Fin d → ℕ+ := fun i ↦ p.toPNat ^ v i

lemma primePowVec_def (p : Nat.Primes) (v : Fin d → ℕ) :
    primePowVec p v = fun i ↦ p.toPNat ^ v i := by rfl
@[simp, grind =] lemma primePowVec_apply (p : Nat.Primes) (v : Fin d → ℕ) (i : Fin d) :
    primePowVec p v i = p.toPNat ^ v i := by rfl
@[simp, grind =] lemma primePowVec_zero (p : Nat.Primes) :
    primePowVec p (0 : Fin d → ℕ) = 1 := by ext i; simp [primePowVec_apply]

/-- Prime-power vectors convert vector addition into pointwise multiplication. -/
lemma primePowVec_add (p : Nat.Primes) (u v : Fin d → ℕ) :
    primePowVec p (u + v) = primePowVec p u * primePowVec p v := by
  ext i; simp [primePowVec_apply, pow_add]

/-- Finite-sum law for `primePowVec`:
$p^{\sum_{i \in s} \mathbf{f}(i)} = \prod_{i \in s} p^{\mathbf{f}(i)}$. -/
lemma primePowVec_sum {ι : Type*} (p : Nat.Primes) (s : Finset ι) (f : ι → Fin d → ℕ) :
    primePowVec p (∑ i ∈ s, f i) = ∏ i ∈ s, primePowVec p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.prod_insert hat, primePowVec_add, ih]

/-- The $p$-adic valuation vector $V_p(\mathbf{w}) \in \mathbb{N}^d$, computed coordinatewise. -/
def valVec (p : Nat.Primes) (w : Fin d → ℕ+) : Fin d → ℕ := fun i ↦ valNat p (w i)

lemma valVec_def (p : Nat.Primes) (w : Fin d → ℕ+) :
    valVec p w = fun i ↦ valNat p (w i) := by rfl
@[simp, grind =] lemma valVec_apply (p : Nat.Primes) (w : Fin d → ℕ+) (i : Fin d) :
    valVec p w i = valNat p (w i) := by rfl
@[simp, grind =] lemma valVec_one (p : Nat.Primes) : valVec p (1 : Fin d → ℕ+) = 0 := by
  ext i; simp
@[simp, grind =] lemma valVec_mul (p : Nat.Primes) (u v : Fin d → ℕ+) :
    valVec p (u * v) = valVec p u + valVec p v := by ext i; simp
@[simp, grind =] lemma valVec_prod {ι : Type*} (p : Nat.Primes) (s : Finset ι)
    (f : ι → Fin d → ℕ+) : valVec p (∏ i ∈ s, f i) = ∑ i ∈ s, valVec p (f i) := by
  ext j; simp [Finset.prod_apply, Finset.sum_apply]
@[simp, grind =] lemma valVec_primePowVec_self (p : Nat.Primes) (v : Fin d → ℕ) :
    valVec p (primePowVec p v) = v := by ext i; simp
@[simp, grind =] lemma valVec_primePowVec_ne {p q : Nat.Primes} (h : p ≠ q) (v : Fin d → ℕ) :
    valVec p (primePowVec q v) = 0 := by ext i; simp [h]

/-- Two vectors in $(\mathbb{N}_+)^d$ are equal if and only if their $p$-adic valuation vectors
agree at every prime $p$. -/
theorem vec_eq_iff_forall_valVec_eq (u v : Fin d → ℕ+) :
    u = v ↔ ∀ p : Nat.Primes, valVec p u = valVec p v := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  ext i; exact (eq_iff_forall_valNat_eq (u i) (v i)).mpr fun p ↦ congrFun (h p) i

/-- The finite set of primes $p$ for which $V_p(\mathbf{w}) \ne \mathbf{0}$. -/
def primeSupport (w : Fin d → ℕ+) : Finset Nat.Primes :=
  Finset.univ.biUnion fun i : Fin d ↦
    Finset.image (β := Nat.Primes)
      (fun q ↦ ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩) (w i : ℕ).primeFactors.attach

lemma primeSupport_def (w : Fin d → ℕ+) :
    primeSupport w = Finset.univ.biUnion fun i : Fin d ↦ Finset.image (β := Nat.Primes)
      (fun q ↦ ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩) (w i : ℕ).primeFactors.attach := by rfl

@[simp, grind =] lemma mem_primeSupport_iff {w : Fin d → ℕ+} {p : Nat.Primes} :
    p ∈ primeSupport w ↔ valVec p w ≠ 0 := by
  rw [primeSupport_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, _, hi⟩ h0
    obtain ⟨q, _, hqp⟩ := Finset.mem_image.mp hi
    have hqeq : q.1 = (p : ℕ) := congrArg (fun r : Nat.Primes ↦ (r : ℕ)) hqp
    have hval : (w i : ℕ).factorization (p : ℕ) = 0 := by
      rw [← valNat_eq_factorization]; exact congrFun h0 i
    exact (Finsupp.mem_support_iff.mp (hqeq ▸ q.2)) hval
  · intro hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hmem : (p : ℕ) ∈ (w i : ℕ).primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, ← valNat_eq_factorization]
      exact hi
    exact ⟨i, Finset.mem_univ i, Finset.mem_image.mpr
      ⟨⟨(p : ℕ), hmem⟩, Finset.mem_attach _ _, Nat.Primes.coe_nat_injective rfl⟩⟩

@[simp, grind =] lemma primeSupport_one : primeSupport (1 : Fin d → ℕ+) = ∅ := by ext p; simp

/-- **Vector Factorization Identity** over any finite set of primes containing `primeSupport w`:
$\prod_{p \in F} p^{V_p(\mathbf{w})} = \mathbf{w}$. -/
theorem prod_primePowVec_valVec_of_subset (w : Fin d → ℕ+) {F : Finset Nat.Primes}
    (hF : primeSupport w ⊆ F) : (∏ p ∈ F, primePowVec p (valVec p w)) = w := by
  rw [vec_eq_iff_forall_valVec_eq]
  intro q; rw [valVec_prod]
  by_cases hq : q ∈ F
  · rw [Finset.sum_eq_single q]
    · simp
    · exact fun p _ hpq ↦ valVec_primePowVec_ne hpq.symm (valVec p w)
    · exact fun hq' ↦ absurd hq hq'
  · have hq0 : valVec q w = 0 := by
      by_contra hne; exact hq (hF (mem_primeSupport_iff.mpr hne))
    rw [hq0, Finset.sum_eq_zero]
    exact fun p hp ↦ valVec_primePowVec_ne (fun heq : q = p ↦ hq (heq ▸ hp)) (valVec p w)

/-- **Vector Factorization Identity**:
$\prod_{p \in \mathrm{supp}(\mathbf{w})} p^{V_p(\mathbf{w})} = \mathbf{w}$. -/
theorem prod_primePowVec_valVec (w : Fin d → ℕ+) :
    (∏ p ∈ primeSupport w, primePowVec p (valVec p w)) = w :=
  prod_primePowVec_valVec_of_subset w (Finset.Subset.refl _)

end VectorValuations

/-! ## Section 3: Coordinate Projection and Standard Basis Vectors -/

section ProjectionAndBasis

section GenericProj

variable {α : Type*} {d : ℕ}

/-- Coordinate projection $\pi_x(\mathbf{v})$ removing coordinate $x \in \mathrm{Fin}(d + 1)$. -/
def projVec (x : Fin (d + 1)) (v : Fin (d + 1) → α) : Fin d → α := x.removeNth v

lemma projVec_def (x : Fin (d + 1)) (v : Fin (d + 1) → α) : projVec x v = x.removeNth v := by rfl
@[simp, grind =] lemma projVec_apply (x : Fin (d + 1)) (v : Fin (d + 1) → α) (i : Fin d) :
    projVec x v i = v (x.succAbove i) := by rfl

/-- Set projection $\pi_x(S) = \{\pi_x(\mathbf{v}) \mid \mathbf{v} \in S\}$. -/
def projSet (x : Fin (d + 1)) (S : Set (Fin (d + 1) → α)) : Set (Fin d → α) := projVec x '' S

lemma projSet_def (x : Fin (d + 1)) (S : Set (Fin (d + 1) → α)) :
    projSet x S = projVec x '' S := by rfl
@[simp, grind =] lemma mem_projSet_iff {x : Fin (d + 1)} {S : Set (Fin (d + 1) → α)}
    {u : Fin d → α} : u ∈ projSet x S ↔ ∃ v ∈ S, projVec x v = u := by rfl
@[simp, grind =] lemma projSet_empty (x : Fin (d + 1)) :
    projSet x (∅ : Set (Fin (d + 1) → α)) = ∅ := by rw [projSet_def, Set.image_empty]
lemma projSet_union (x : Fin (d + 1)) (S T : Set (Fin (d + 1) → α)) :
    projSet x (S ∪ T) = projSet x S ∪ projSet x T := by rw [projSet_def, Set.image_union]; rfl
lemma projSet_iUnion {ι : Type*} (x : Fin (d + 1)) (S : ι → Set (Fin (d + 1) → α)) :
    projSet x (⋃ i, S i) = ⋃ i, projSet x (S i) := by rw [projSet_def, Set.image_iUnion]; rfl

@[simp, grind =] lemma projVec_zero [Zero α] (x : Fin (d + 1)) :
    projVec x (0 : Fin (d + 1) → α) = 0 := by rfl
@[simp, grind =] lemma projVec_one [One α] (x : Fin (d + 1)) :
    projVec x (1 : Fin (d + 1) → α) = 1 := by rfl
@[simp, grind =] lemma projVec_add [Add α] (x : Fin (d + 1)) (u v : Fin (d + 1) → α) :
    projVec x (u + v) = projVec x u + projVec x v := by rfl
@[simp, grind =] lemma projVec_mul [Mul α] (x : Fin (d + 1)) (u v : Fin (d + 1) → α) :
    projVec x (u * v) = projVec x u * projVec x v := by rfl
@[simp, grind =] lemma projVec_insertNth (x : Fin (d + 1)) (a : α) (v : Fin d → α) :
    projVec x (x.insertNth a v) = v := by
  rw [projVec_def]; exact Fin.removeNth_insertNth (α := fun _ ↦ α) x a v

end GenericProj

/-- The unique empty tuple $\varepsilon \in (\mathbb{N}_+)^0$. -/
def emptyTuple : Fin 0 → ℕ+ := Fin.elim0

lemma emptyTuple_def : emptyTuple = Fin.elim0 := by rfl

/-- The top $0$-ary relation $\top = \{\varepsilon\} \subseteq (\mathbb{N}_+)^0$. -/
def topSet0 : Set (Fin 0 → ℕ+) := {emptyTuple}

lemma topSet0_def : topSet0 = {emptyTuple} := by rfl

/-- Every $0$-tuple equals `emptyTuple`, so $\top = \mathrm{Set.univ}$ on $(\mathbb{N}_+)^0$. -/
theorem topSet0_eq_univ : topSet0 = Set.univ := by
  ext w; simp only [topSet0_def, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact Subsingleton.elim w emptyTuple

@[simp] lemma mem_topSet0 (w : Fin 0 → ℕ+) : w ∈ topSet0 := by rw [topSet0_eq_univ]; trivial

/-- Projecting away the sole coordinate of $S \subseteq (\mathbb{N}_+)^1$ yields $\top$ when
$S$ is nonempty and $\emptyset$ otherwise. -/
theorem projSet_fin_one_eq_ite (S : Set (Fin 1 → ℕ+)) (x : Fin 1) [Decidable S.Nonempty] :
    projSet x S = if S.Nonempty then topSet0 else ∅ := by
  split_ifs with h
  · obtain ⟨v, hv⟩ := h
    ext w; exact ⟨fun _ ↦ mem_topSet0 w, fun _ ↦ ⟨v, hv, Subsingleton.elim _ _⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at h; simp [h]

section NatProjAndBasis

variable {d : ℕ}

@[simp, grind =] lemma valVec_projVec (p : Nat.Primes) (x : Fin (d + 1))
    (w : Fin (d + 1) → ℕ+) : valVec p (projVec x w) = projVec x (valVec p w) := by rfl
@[simp, grind =] lemma projVec_primePowVec (p : Nat.Primes) (x : Fin (d + 1))
    (v : Fin (d + 1) → ℕ) : projVec x (primePowVec p v) = primePowVec p (projVec x v) := by rfl

/-- Coordinate projection $\pi_x$ on $\mathbb{N}^{d + 1}$ as an additive monoid homomorphism. -/
def projAddMonoidHom (x : Fin (d + 1)) : (Fin (d + 1) → ℕ) →+ (Fin d → ℕ) where
  toFun := projVec x
  map_zero' := projVec_zero x
  map_add' := projVec_add x

lemma projAddMonoidHom_def (x : Fin (d + 1)) :
    projAddMonoidHom x = ⟨⟨projVec x, projVec_zero x⟩, projVec_add x⟩ := by rfl
@[simp, grind =] lemma projAddMonoidHom_apply (x : Fin (d + 1)) (v : Fin (d + 1) → ℕ) :
    projAddMonoidHom x v = projVec x v := by rfl

/-- Coordinate projection $\pi_x$ preserves semilinear sets in $\mathbb{N}^{d + 1}$. -/
theorem IsSemilinearSet.projSet (x : Fin (d + 1)) {α : Set (Fin (d + 1) → ℕ)}
    (hα : IsSemilinearSet α) : IsSemilinearSet (projSet x α) := by
  rw [projSet_def]; exact hα.image (projAddMonoidHom x)

/-- The $i$-th standard basis vector $\mathbf{e}_i \in \mathbb{N}^d$. -/
def basisVec (i : Fin d) : Fin d → ℕ := fun k ↦ if k = i then 1 else 0

lemma basisVec_def (i : Fin d) : basisVec i = fun k ↦ if k = i then 1 else 0 := by rfl
@[simp, grind =] lemma basisVec_apply (i k : Fin d) :
    basisVec i k = if k = i then 1 else 0 := by rfl
lemma basisVec_ne_zero (i : Fin d) : basisVec i ≠ 0 := fun h ↦ by
  have hi : basisVec i i = 0 := congrFun h i; simp at hi

/-- The indicator vector $\mathbf{e}_{ij} \in \mathbb{N}^d$ with entry $1$ at $i$ and $j$, and
$0$ elsewhere; in particular $\mathbf{e}_{ii} = \mathbf{e}_i$. -/
def pairVec (i j : Fin d) : Fin d → ℕ := fun k ↦ if k = i ∨ k = j then 1 else 0

lemma pairVec_def (i j : Fin d) : pairVec i j = fun k ↦ if k = i ∨ k = j then 1 else 0 := by rfl
@[simp, grind =] lemma pairVec_apply (i j k : Fin d) :
    pairVec i j k = if k = i ∨ k = j then 1 else 0 := by rfl
/-- Diagonal indicator vector identity $\mathbf{e}_{ii} = \mathbf{e}_i$. -/
@[simp, grind =] lemma pairVec_self (i : Fin d) : pairVec i i = basisVec i := by ext k; simp
lemma pairVec_comm (i j : Fin d) : pairVec i j = pairVec j i := by ext k; simp [or_comm]

/-- For distinct coordinates $i \ne j$, $\mathbf{e}_{ij} = \mathbf{e}_i + \mathbf{e}_j$. -/
lemma pairVec_eq_add_of_ne {i j : Fin d} (hij : i ≠ j) :
    pairVec i j = basisVec i + basisVec j := by
  ext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · simp [hki, hkj]

end NatProjAndBasis

end ProjectionAndBasis

/-! ## Section 4: Bipartite Graph Matching Lemma -/

section BipartiteMatching

/-- **Bipartite Matching Union Lemma** (`CoversSet` form): if matchings $M_1, M_2$ in a bipartite
graph $G = (L \cup R, E)$ cover $L' \subseteq L$ and $R' \subseteq R$, then there exists a
matching $M \subseteq M_1 \cup M_2$ covering $L' \cup R'$. -/
theorem exists_matching_union {L R : Type*} {G : BipartiteGraph L R}
    {L' : Set L} {R' : Set R} {M₁ M₂ : Set (L × R)}
    (hM₁ : G.IsMatching M₁) (hC₁ : BipartiteGraph.CoversSet M₁ (Sum.inl '' L'))
    (hM₂ : G.IsMatching M₂) (hC₂ : BipartiteGraph.CoversSet M₂ (Sum.inr '' R')) :
    ∃ M ⊆ M₁ ∪ M₂, G.IsMatching M ∧
      BipartiteGraph.CoversSet M ((Sum.inl '' L') ∪ (Sum.inr '' R')) :=
  BipartiteGraph.exists_isMatching_coversSet_union hM₁ hC₁ hM₂ hC₂

/-- **Bipartite Matching Union Lemma** (`CoversTop`/`CoversBot` form): if matchings $M_1, M_2$ in
$G = (L \cup R, E)$ cover $L' \subseteq L$ on the left and $R' \subseteq R$ on the right, then
there exists a matching $M \subseteq M_1 \cup M_2$ covering both $L'$ and $R'$. -/
theorem exists_matching_coversTop_coversBot {L R : Type*} {G : BipartiteGraph L R}
    {L' : Set L} {R' : Set R} {M₁ M₂ : Set (L × R)}
    (hM₁ : G.IsMatching M₁) (hC₁ : BipartiteGraph.CoversTop M₁ L')
    (hM₂ : G.IsMatching M₂) (hC₂ : BipartiteGraph.CoversBot M₂ R') :
    ∃ M ⊆ M₁ ∪ M₂, G.IsMatching M ∧
      BipartiteGraph.CoversTop M L' ∧ BipartiteGraph.CoversBot M R' :=
  BipartiteGraph.exists_isMatching_coversTop_coversBot hM₁ hC₁ hM₂ hC₂

end BipartiteMatching

/-! ## Section 5: Skolemian and Semiskolemian Sets -/

section SkolemianSets

variable {d : ℕ}

/-- The prime-power product set $\mathrm{Def}(\alpha_1, \ldots, \alpha_n; \alpha) \subseteq
(\mathbb{N}_+)^d$ over pairwise distinct primes $p_i, q_j$ with $\mathbf{v}_i \in \alpha_i$ and
$\mathbf{u}_j \in \alpha$. -/
def skolemDef {n : ℕ} (αs : Fin n → Set (Fin d → ℕ)) (α : Set (Fin d → ℕ)) :
    Set (Fin d → ℕ+) :=
  { w | ∃ (k : ℕ) (ps : Fin n → Nat.Primes) (qs : Fin k → Nat.Primes)
      (vs : Fin n → Fin d → ℕ) (us : Fin k → Fin d → ℕ),
      Function.Injective (Sum.elim ps qs) ∧ (∀ i, vs i ∈ αs i) ∧ (∀ j, us j ∈ α) ∧
      w = (∏ i, primePowVec (ps i) (vs i)) * (∏ j, primePowVec (qs j) (us j)) }

lemma skolemDef_def {n : ℕ} (αs : Fin n → Set (Fin d → ℕ)) (α : Set (Fin d → ℕ)) :
    skolemDef αs α =
      { w | ∃ (k : ℕ) (ps : Fin n → Nat.Primes) (qs : Fin k → Nat.Primes)
          (vs : Fin n → Fin d → ℕ) (us : Fin k → Fin d → ℕ),
          Function.Injective (Sum.elim ps qs) ∧ (∀ i, vs i ∈ αs i) ∧ (∀ j, us j ∈ α) ∧
          w = (∏ i, primePowVec (ps i) (vs i)) * (∏ j, primePowVec (qs j) (us j)) } := by rfl

lemma mem_skolemDef_iff {n : ℕ} {αs : Fin n → Set (Fin d → ℕ)} {α : Set (Fin d → ℕ)}
    {w : Fin d → ℕ+} :
    w ∈ skolemDef αs α ↔
      ∃ (k : ℕ) (ps : Fin n → Nat.Primes) (qs : Fin k → Nat.Primes)
        (vs : Fin n → Fin d → ℕ) (us : Fin k → Fin d → ℕ),
        Function.Injective (Sum.elim ps qs) ∧ (∀ i, vs i ∈ αs i) ∧ (∀ j, us j ∈ α) ∧
        w = (∏ i, primePowVec (ps i) (vs i)) * (∏ j, primePowVec (qs j) (us j)) := by rfl

/-- The zero-clause prime-power product set $\mathrm{Def}(\alpha) = \mathrm{Def}(; \alpha)$. -/
def skolemDefZero (α : Set (Fin d → ℕ)) : Set (Fin d → ℕ+) := skolemDef Fin.elim0 α

lemma skolemDefZero_def (α : Set (Fin d → ℕ)) : skolemDefZero α = skolemDef Fin.elim0 α := by rfl

private lemma valVec_prod_primePowVec_at {m : ℕ} {ps : Fin m → Nat.Primes}
    (hps : Function.Injective ps) (vs : Fin m → Fin d → ℕ) (i₀ : Fin m) :
    valVec (ps i₀) (∏ i, primePowVec (ps i) (vs i)) = vs i₀ := by
  rw [valVec_prod, Finset.sum_eq_single i₀]
  · simp
  · exact fun i _ hi ↦ valVec_primePowVec_ne (fun h ↦ hi (hps h.symm)) (vs i)
  · exact fun h ↦ absurd (Finset.mem_univ i₀) h

private lemma valVec_prod_primePowVec_of_not_mem {m : ℕ} {ps : Fin m → Nat.Primes}
    {q : Nat.Primes} (hq : q ∉ Set.range ps) (vs : Fin m → Fin d → ℕ) :
    valVec q (∏ i, primePowVec (ps i) (vs i)) = 0 := by
  rw [valVec_prod]
  exact Finset.sum_eq_zero fun i _ ↦ valVec_primePowVec_ne (fun h ↦ hq ⟨i, h.symm⟩) (vs i)

/-- Valuation characterization of `skolemDef`: $\mathbf{w} \in \mathrm{Def}(\alpha_1, \ldots,
\alpha_n; \alpha)$ if and only if there exist pairwise distinct primes $p_1, \ldots, p_n$ with
$V_{p_i}(\mathbf{w}) \in \alpha_i$ and $V_q(\mathbf{w}) \in \alpha$ for all other primes $q$ with
$V_q(\mathbf{w}) \ne \mathbf{0}$. -/
theorem mem_skolemDef_iff_valVec {n : ℕ} {αs : Fin n → Set (Fin d → ℕ)}
    {α : Set (Fin d → ℕ)} {w : Fin d → ℕ+} :
    w ∈ skolemDef αs α ↔
      ∃ ps : Fin n → Nat.Primes, Function.Injective ps ∧
        (∀ i, valVec (ps i) w ∈ αs i) ∧
        ∀ q : Nat.Primes, q ∉ Set.range ps → valVec q w ≠ 0 → valVec q w ∈ α := by
  classical
  rw [mem_skolemDef_iff]
  constructor
  · rintro ⟨k, ps, qs, vs, us, hinj, hvs, hus, rfl⟩
    have hps_inj : Function.Injective ps := hinj.comp Sum.inl_injective
    have hqs_inj : Function.Injective qs := hinj.comp Sum.inr_injective
    refine ⟨ps, hps_inj, fun i ↦ ?_, fun q hq_range hq_ne ↦ ?_⟩
    · have hnot : ps i ∉ Set.range qs := fun ⟨j, hj⟩ ↦ Sum.inl_ne_inr (hinj hj.symm)
      rw [valVec_mul, valVec_prod_primePowVec_at hps_inj,
        valVec_prod_primePowVec_of_not_mem hnot, add_zero]
      exact hvs i
    · rw [valVec_mul, valVec_prod_primePowVec_of_not_mem hq_range, zero_add] at hq_ne ⊢
      have hq_mem : q ∈ Set.range qs := by
        by_contra hnot; exact hq_ne (valVec_prod_primePowVec_of_not_mem hnot us)
      obtain ⟨j₀, rfl⟩ := hq_mem
      rw [valVec_prod_primePowVec_at hqs_inj]; exact hus j₀
  · rintro ⟨ps, hps_inj, hvs, hα⟩
    let Q : Finset Nat.Primes := primeSupport w \ Finset.univ.image ps
    let e : Fin Q.card ≃ Q := (Fintype.equivFinOfCardEq (Fintype.card_coe Q)).symm
    let qs : Fin Q.card → Nat.Primes := fun j ↦ (e j).1
    have hq_mem : ∀ j, valVec (qs j) w ≠ 0 ∧ ∀ i, ps i ≠ qs j := fun j ↦ by
      simpa only [Q, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
        not_exists, mem_primeSupport_iff] using (e j).2
    refine ⟨Q.card, ps, qs, fun i ↦ valVec (ps i) w, fun j ↦ valVec (qs j) w, ?_, hvs,
      fun j ↦ hα (qs j) (fun ⟨i, hi⟩ ↦ (hq_mem j).2 i hi) (hq_mem j).1, ?_⟩
    · rintro (i₁ | j₁) (i₂ | j₂) heq
      · exact congrArg Sum.inl (hps_inj heq)
      · exact absurd heq ((hq_mem j₂).2 i₁)
      · exact absurd heq.symm ((hq_mem j₁).2 i₂)
      · exact congrArg Sum.inr (e.injective (Subtype.ext heq))
    · have hsub : primeSupport w ⊆ Finset.univ.image ps ∪ Q := fun p hp ↦ by
        by_cases hm : p ∈ Finset.univ.image ps
        · exact Finset.mem_union_left Q hm
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, hm⟩)
      calc
        w = ∏ p ∈ Finset.univ.image ps ∪ Q, primePowVec p (valVec p w) :=
            (prod_primePowVec_valVec_of_subset w hsub).symm
        _ = (∏ p ∈ Finset.univ.image ps, primePowVec p (valVec p w)) *
              (∏ p ∈ Q, primePowVec p (valVec p w)) := Finset.prod_union disjoint_sdiff_self_right
        _ = (∏ i : Fin n, primePowVec (ps i) (valVec (ps i) w)) *
              (∏ j : Fin Q.card, primePowVec (qs j) (valVec (qs j) w)) := by
            congr 1
            · exact Finset.prod_image fun _ _ _ _ h ↦ hps_inj h
            · rw [← Finset.prod_coe_sort Q]
              exact (Fintype.prod_equiv e (fun j ↦ primePowVec (qs j) (valVec (qs j) w))
                (fun p ↦ primePowVec p.1 (valVec p.1 w)) fun _ ↦ rfl).symm

/-- Valuation characterization of `skolemDef` when $\mathbf{0} \in \alpha$, dropping
$V_q(\mathbf{w}) \ne \mathbf{0}$. -/
theorem mem_skolemDef_iff_valVec_all {n : ℕ} {αs : Fin n → Set (Fin d → ℕ)}
    {α : Set (Fin d → ℕ)} (h0α : (0 : Fin d → ℕ) ∈ α) {w : Fin d → ℕ+} :
    w ∈ skolemDef αs α ↔
      ∃ ps : Fin n → Nat.Primes, Function.Injective ps ∧
        (∀ i, valVec (ps i) w ∈ αs i) ∧
        ∀ q : Nat.Primes, q ∉ Set.range ps → valVec q w ∈ α := by
  rw [mem_skolemDef_iff_valVec]
  refine exists_congr fun ps ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h q hq ↦ (eq_or_ne (valVec q w) 0).elim (fun h0 ↦ h0.symm ▸ h0α) (h q hq),
      fun h q hq _ ↦ h q hq⟩

/-- Valuation characterization of `skolemDefZero` on nonzero valuations. -/
theorem mem_skolemDefZero_iff_ne_zero {α : Set (Fin d → ℕ)} {w : Fin d → ℕ+} :
    w ∈ skolemDefZero α ↔ ∀ q : Nat.Primes, valVec q w ≠ 0 → valVec q w ∈ α := by
  rw [skolemDefZero_def, mem_skolemDef_iff_valVec]
  exact ⟨fun ⟨_, _, _, hα⟩ q hne ↦ hα q (fun ⟨i, _⟩ ↦ i.elim0) hne,
    fun h ↦ ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun q _ hne ↦ h q hne⟩⟩

/-- Valuation characterization of `skolemDefZero` when $\mathbf{0} \in \alpha$. -/
theorem mem_skolemDefZero_iff {α : Set (Fin d → ℕ)} (h0α : (0 : Fin d → ℕ) ∈ α)
    {w : Fin d → ℕ+} : w ∈ skolemDefZero α ↔ ∀ q : Nat.Primes, valVec q w ∈ α := by
  rw [skolemDefZero_def, mem_skolemDef_iff_valVec_all h0α]
  exact ⟨fun ⟨_, _, _, hα⟩ q ↦ hα q fun ⟨i, _⟩ ↦ i.elim0,
    fun h ↦ ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun q _ ↦ h q⟩⟩

/-- If some clause $\alpha_i$ is empty, then $\mathrm{Def}(\alpha_1, \ldots, \alpha_n; \alpha)
= \emptyset$. -/
theorem skolemDef_eq_empty_of_eq_empty {n : ℕ} {αs : Fin n → Set (Fin d → ℕ)}
    {α : Set (Fin d → ℕ)} (i : Fin n) (hi : αs i = ∅) : skolemDef αs α = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨_, _, hvs, _⟩ := mem_skolemDef_iff_valVec.mp hw
  have hmem := hvs i; rwa [hi] at hmem

/-- Reindexing the clauses along `e : Fin n₁ ≃ Fin n₂` leaves `skolemDef` unchanged. -/
theorem skolemDef_reindex {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂)
    (αs : Fin n₂ → Set (Fin d → ℕ)) (α : Set (Fin d → ℕ)) :
    skolemDef (αs ∘ e) α = skolemDef αs α := by
  ext w; rw [mem_skolemDef_iff_valVec, mem_skolemDef_iff_valVec]
  constructor
  · rintro ⟨ps, hps, hvs, hα⟩
    refine ⟨ps ∘ e.symm, hps.comp e.symm.injective,
      fun i ↦ by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hvs (e.symm i),
      fun q hq hne ↦ hα q (fun ⟨i, hi⟩ ↦ hq ⟨e i, by simpa using hi⟩) hne⟩
  · rintro ⟨ps, hps, hvs, hα⟩
    exact ⟨ps ∘ e, hps.comp e.injective, fun i ↦ hvs (e i),
      fun q hq hne ↦ hα q (fun ⟨i, hi⟩ ↦ hq ⟨e.symm i, by simpa using hi⟩) hne⟩

/-- A subset $S \subseteq (\mathbb{N}_+)^d$ is *skolemian* if there exist semilinear sets
$\alpha_1, \ldots, \alpha_n, \alpha \subseteq \mathbb{N}^d$ with $\mathbf{0} \in \alpha$ and
$\mathbf{0} \notin \alpha_i$ such that $S = \mathrm{Def}(\alpha_1, \ldots, \alpha_n; \alpha)$. -/
def IsSkolemian (S : Set (Fin d → ℕ+)) : Prop :=
  ∃ (n : ℕ) (αs : Fin n → Set (Fin d → ℕ)) (α : Set (Fin d → ℕ)),
    (∀ i, IsSemilinearSet (αs i)) ∧ IsSemilinearSet α ∧
    (0 : Fin d → ℕ) ∈ α ∧ (∀ i, (0 : Fin d → ℕ) ∉ αs i) ∧ S = skolemDef αs α

lemma isSkolemian_def (S : Set (Fin d → ℕ+)) :
    IsSkolemian S =
      ∃ (n : ℕ) (αs : Fin n → Set (Fin d → ℕ)) (α : Set (Fin d → ℕ)),
        (∀ i, IsSemilinearSet (αs i)) ∧ IsSemilinearSet α ∧
        (0 : Fin d → ℕ) ∈ α ∧ (∀ i, (0 : Fin d → ℕ) ∉ αs i) ∧ S = skolemDef αs α := by rfl

lemma isSkolemian_iff {S : Set (Fin d → ℕ+)} :
    IsSkolemian S ↔
      ∃ (n : ℕ) (αs : Fin n → Set (Fin d → ℕ)) (α : Set (Fin d → ℕ)),
        (∀ i, IsSemilinearSet (αs i)) ∧ IsSemilinearSet α ∧
        (0 : Fin d → ℕ) ∈ α ∧ (∀ i, (0 : Fin d → ℕ) ∉ αs i) ∧ S = skolemDef αs α := by rfl

lemma IsSkolemian.of_skolemDef {n : ℕ} {αs : Fin n → Set (Fin d → ℕ)} {α : Set (Fin d → ℕ)}
    (hαs : ∀ i, IsSemilinearSet (αs i)) (hα : IsSemilinearSet α)
    (h0α : (0 : Fin d → ℕ) ∈ α) (h0αs : ∀ i, (0 : Fin d → ℕ) ∉ αs i) :
    IsSkolemian (skolemDef αs α) :=
  isSkolemian_iff.mpr ⟨n, αs, α, hαs, hα, h0α, h0αs, rfl⟩

lemma isSkolemian_skolemDefZero {α : Set (Fin d → ℕ)} (hα : IsSemilinearSet α)
    (h0α : (0 : Fin d → ℕ) ∈ α) : IsSkolemian (skolemDefZero α) := by
  rw [skolemDefZero_def]
  exact IsSkolemian.of_skolemDef (fun i ↦ i.elim0) hα h0α (fun i ↦ i.elim0)

/-- The empty set $\emptyset \subseteq (\mathbb{N}_+)^d$ is skolemian via
$\mathrm{Def}(\emptyset; \{\mathbf{0}\})$. -/
theorem IsSkolemian.empty : IsSkolemian (∅ : Set (Fin d → ℕ+)) :=
  isSkolemian_iff.mpr ⟨1, fun _ ↦ ∅, {0}, fun _ ↦ IsSemilinearSet.empty,
    IsSemilinearSet.singleton 0, Set.mem_singleton 0, fun _ ↦ Set.notMem_empty 0,
    (skolemDef_eq_empty_of_eq_empty (0 : Fin 1) rfl).symm⟩

/-- The full space `Set.univ` on $(\mathbb{N}_+)^d$ is skolemian via
$\mathrm{Def}(\mathbb{N}^d)$. -/
theorem IsSkolemian.univ : IsSkolemian (Set.univ : Set (Fin d → ℕ+)) := by
  have heq : (Set.univ : Set (Fin d → ℕ+)) = skolemDefZero Set.univ := by
    ext w; simp [mem_skolemDefZero_iff (Set.mem_univ (0 : Fin d → ℕ))]
  rw [heq]; exact isSkolemian_skolemDefZero IsSemilinearSet.univ (Set.mem_univ 0)

/-- A subset $S \subseteq (\mathbb{N}_+)^d$ is *semiskolemian* if it is a finite union of
skolemian sets. -/
def IsSemiskolemian (S : Set (Fin d → ℕ+)) : Prop :=
  ∃ (m : ℕ) (Ss : Fin m → Set (Fin d → ℕ+)), (∀ j, IsSkolemian (Ss j)) ∧ S = ⋃ j, Ss j

lemma isSemiskolemian_def (S : Set (Fin d → ℕ+)) :
    IsSemiskolemian S =
      ∃ (m : ℕ) (Ss : Fin m → Set (Fin d → ℕ+)),
        (∀ j, IsSkolemian (Ss j)) ∧ S = ⋃ j, Ss j := by rfl

lemma isSemiskolemian_iff {S : Set (Fin d → ℕ+)} :
    IsSemiskolemian S ↔
      ∃ (m : ℕ) (Ss : Fin m → Set (Fin d → ℕ+)),
        (∀ j, IsSkolemian (Ss j)) ∧ S = ⋃ j, Ss j := by rfl

/-- Since `∅` is skolemian, a set is semiskolemian if and only if it is a union of `m ≥ 1`
skolemian sets. -/
theorem isSemiskolemian_iff_nonempty_iUnion {S : Set (Fin d → ℕ+)} :
    IsSemiskolemian S ↔
      ∃ m ≥ 1, ∃ Ss : Fin m → Set (Fin d → ℕ+),
        (∀ j, IsSkolemian (Ss j)) ∧ S = ⋃ j, Ss j := by
  rw [isSemiskolemian_iff]
  constructor
  · rintro ⟨m, Ss, hSs, hS⟩
    cases m with
    | zero => exact ⟨1, le_rfl, fun _ ↦ ∅, fun _ ↦ IsSkolemian.empty, by simpa using hS⟩
    | succ k => exact ⟨k + 1, Nat.succ_pos k, Ss, hSs, hS⟩
  · rintro ⟨m, _, Ss, hSs, hS⟩; exact ⟨m, Ss, hSs, hS⟩

lemma IsSkolemian.isSemiskolemian {S : Set (Fin d → ℕ+)} (hS : IsSkolemian S) :
    IsSemiskolemian S :=
  isSemiskolemian_iff.mpr ⟨1, fun _ ↦ S, fun _ ↦ hS, by simp [Set.iUnion_const]⟩

lemma IsSemiskolemian.empty : IsSemiskolemian (∅ : Set (Fin d → ℕ+)) :=
  IsSkolemian.empty.isSemiskolemian

lemma IsSemiskolemian.univ : IsSemiskolemian (Set.univ : Set (Fin d → ℕ+)) :=
  IsSkolemian.univ.isSemiskolemian

/-- Semiskolemian sets are closed under binary union. -/
theorem IsSemiskolemian.union {S T : Set (Fin d → ℕ+)}
    (hS : IsSemiskolemian S) (hT : IsSemiskolemian T) : IsSemiskolemian (S ∪ T) := by
  obtain ⟨m₁, Ss₁, hSs₁, rfl⟩ := isSemiskolemian_iff.mp hS
  obtain ⟨m₂, Ss₂, hSs₂, rfl⟩ := isSemiskolemian_iff.mp hT
  refine isSemiskolemian_iff.mpr
    ⟨m₁ + m₂, fun k ↦ Sum.elim Ss₁ Ss₂ (finSumFinEquiv.symm k), fun k ↦ ?_, ?_⟩
  · cases h : finSumFinEquiv.symm k with
    | inl i => simpa [h] using hSs₁ i
    | inr j => simpa [h] using hSs₂ j
  · ext w; simp only [Set.mem_union, Set.mem_iUnion]
    refine ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨finSumFinEquiv (Sum.inl i), by simpa using hi⟩)
        (fun ⟨j, hj⟩ ↦ ⟨finSumFinEquiv (Sum.inr j), by simpa using hj⟩), fun ⟨k, hk⟩ ↦ ?_⟩
    cases h : finSumFinEquiv.symm k with
    | inl i => rw [h] at hk; exact Or.inl ⟨i, hk⟩
    | inr j => rw [h] at hk; exact Or.inr ⟨j, hk⟩

/-- Semiskolemian sets are closed under `Fin`-indexed unions. -/
theorem IsSemiskolemian.iUnion_fin {k : ℕ} {Ss : Fin k → Set (Fin d → ℕ+)}
    (hSs : ∀ i, IsSemiskolemian (Ss i)) : IsSemiskolemian (⋃ i, Ss i) := by
  induction k with
  | zero => simpa using (IsSemiskolemian.empty (d := d))
  | succ k ih =>
    have heq : (⋃ i : Fin (k + 1), Ss i) = (⋃ i : Fin k, Ss i.castSucc) ∪ Ss (Fin.last k) := by
      ext w; simp only [Set.mem_iUnion, Set.mem_union]
      exact ⟨fun ⟨i, hi⟩ ↦ Fin.lastCases (fun h ↦ Or.inr h) (fun j h ↦ Or.inl ⟨j, h⟩) i hi,
        fun h ↦ h.elim (fun ⟨j, hj⟩ ↦ ⟨j.castSucc, hj⟩) (fun h ↦ ⟨Fin.last k, h⟩)⟩
    rw [heq]; exact (ih fun j ↦ hSs j.castSucc).union (hSs (Fin.last k))

/-- Semiskolemian sets are closed under `Finset`-indexed unions. -/
theorem IsSemiskolemian.biUnion_finset {ι : Type*} {s : Finset ι} {Ss : ι → Set (Fin d → ℕ+)}
    (hSs : ∀ i ∈ s, IsSemiskolemian (Ss i)) : IsSemiskolemian (⋃ i ∈ s, Ss i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IsSemiskolemian.empty (d := d))
  | insert a t hat ih =>
    rw [Finset.set_biUnion_insert]
    exact (hSs a (Finset.mem_insert_self a t)).union
      (ih fun i hi ↦ hSs i (Finset.mem_insert_of_mem hi))

end SkolemianSets

end Papers.arxiv_2510_02062
