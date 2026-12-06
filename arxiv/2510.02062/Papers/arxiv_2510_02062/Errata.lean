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

public import Mathlib.ModelTheory.Definability
public import Papers.arxiv_2510_02062.Basic

/-!
# Verified Counterexamples for Statement Discrepancies in `arXiv:2510.02062v1`

Formalizes self-contained counterexamples and formalization notes on canonical carriers (`ℕ`, `ℕ+`,
`mulLanguage`, `skolemDef`, `IsSkolemian`, `IsSemiskolemian`) documenting three statement
discrepancies in Łukasz Kamiński's *Definable sets in Skolem arithmetic* (`arXiv:2510.02062v1`,
`skolem.tex`).

## Main declarations

- `not_exists_isGreatest_pow_dvd_zero`, `zero_ne_one_and_forall_padicValNat_eq`,
  `definable_singleton_zero_in_nat_mul`, `not_exists_primePowProdUnion_eq_singleton_zero`:
  including $0$ in the multiplicative carrier breaks maximum prime-power exponents,
  prime-valuation injectivity, and prime-power product representations (while `NatTheory.lean`
  extends decidability and slice-semiskolemian definability to full `ℕ`).
- `IsLiteralCorrectSet`, `isLiteralCorrectSet_insert_none_none`,
  `literalCorrect_singleton_none_none_violates_zero_notMem`: unconstrained membership $(0, 0) \in P$
  in literal `correct` sets introduces the clause $\alpha \cap \beta$ containing $\mathbf{0}$.
- `errataAlpha1`, `errataAlpha`, `errataProjSourceSet`, `isSkolemian_errataProjSourceSet`,
  `zero_mem_projSet_errataAlpha1`, `projSet_errataProjSourceSet_eq`,
  `not_isSkolemian_projSet_errataProjSourceSet`, `isSemiskolemian_projSet_errataProjSourceSet`:
  projecting a coordinate from a skolemian set may place $\mathbf{0}$ into $\pi_x(\alpha_i)$ and
  yield a semiskolemian set $\{1\} \cup \mathbb{P}$ that is not skolemian.

## Source correspondence

Corresponds to statement discrepancies noted for `skolem.tex`
(`arXiv:2510.02062v1`):
- Domain convention for $\mathbb{N}$ vs. $\mathbb{N}_+$ (lines 29, 95–100, 236–241):
  `not_exists_isGreatest_pow_dvd_zero`, `zero_ne_one_and_forall_padicValNat_eq`,
  `definable_singleton_zero_in_nat_mul`, `not_exists_primePowProdUnion_eq_singleton_zero`.
- Intersection `correct` sets and $(0, 0) \notin P$ (lines 282–296): `IsLiteralCorrectSet`,
  `isLiteralCorrectSet_insert_none_none`, `literalCorrect_singleton_none_none_violates_zero_notMem`.
- Coordinate projection of skolemian sets (lines 418–429): `errataAlpha1`, `errataAlpha`,
  `errataProjSourceSet`, `isSkolemian_errataProjSourceSet`, `zero_mem_projSet_errataAlpha1`,
  `projSet_errataProjSourceSet_eq`, `not_isSkolemian_projSet_errataProjSourceSet`,
  `isSemiskolemian_projSet_errataProjSourceSet`.

## Formalization Notes

- Lines 29, 95–100, 236–241 use $\mathbb{N}$ both for the multiplicative domain (requiring
  $\mathbb{N}_+$ for prime-power factorizations, with `NatTheory.lean` extending decidability and
  slice characterization to full $\mathbb{N}$) and for prime-exponent vectors (requiring
  $0 \in \mathbb{N}$).
- Lines 282–296 omit $(0, 0) \notin P$ (alongside $\alpha_0 = \alpha$, $\beta_0 = \beta$ and empty
  clause guards) when defining `correct` index pairs for intersections of skolemian sets.
- Lines 418–429 state that coordinate projection preserves skolemian sets via
  $\pi_x(S) = \mathrm{Def}(\pi_x(\alpha_1), \ldots, \pi_x(\alpha_n); \pi_x(\alpha))$, whereas
  $\mathbf{0}$ may belong to $\pi_x(\alpha_i)$ and $\pi_x(S)$ need only be semiskolemian.
-/

public section

namespace Papers.arxiv_2510_02062

open FirstOrder

/-! ## Section 1: Multiplicative Carrier $\mathbb{N}_+$ vs. Nonnegative Integers $\mathbb{N}$ -/

section ZeroDomainDiscrepancy

/-- For $N = 0 \in \mathbb{N}$ and any prime $p$, every power $p^k$ divides $0$, so the set
$\{k \in \mathbb{N} \mid p^k \mid 0\}$ has no greatest element. -/
theorem not_exists_isGreatest_pow_dvd_zero (p : Nat.Primes) :
    ¬ ∃ n : ℕ, IsGreatest {k : ℕ | (p : ℕ) ^ k ∣ (0 : ℕ)} n := by
  rintro ⟨n, -, hmax⟩
  exact Nat.not_succ_le_self n (hmax (dvd_zero ((p : ℕ) ^ (n + 1))))

/-- Under totalized $p$-adic valuations on $\mathbb{N}$, the distinct nonnegative integers $0$ and
$1$ have identical prime valuations `padicValNat p 0 = padicValNat p 1 = 0` at every prime $p$. -/
theorem zero_ne_one_and_forall_padicValNat_eq :
    (0 : ℕ) ≠ 1 ∧ ∀ p : Nat.Primes, padicValNat (p : ℕ) 0 = padicValNat (p : ℕ) 1 := by
  refine ⟨Nat.zero_ne_one, fun p ↦ ?_⟩
  have hp : (p : ℕ).Prime := p.prop
  rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp,
    Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp]
  simp

/-- In the multiplicative structure $\langle \mathbb{N}; \cdot, = \rangle$ with $0$ included, the
singleton $\{0\} \subseteq \mathbb{N}^1$ is $\emptyset$-definable by $\forall y,\, x \cdot y = x$,
whereas every finite product of prime powers in $\mathbb{N}$ is strictly positive. -/
theorem definable_singleton_zero_in_nat_mul :
    (∅ : Set ℕ).Definable mulLanguage {w : Fin 1 → ℕ | w 0 = 0} ∧
      ∀ (k : ℕ) (ps : Fin k → Nat.Primes) (us : Fin k → ℕ), 0 < ∏ j, (ps j : ℕ) ^ us j := by
  refine ⟨?_, fun k ps us ↦ Nat.pos_of_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero (us j) (ps j).prop.ne_zero)⟩
  let x : mulLanguage.Term (Fin 1 ⊕ Unit) := Language.Term.var (Sum.inl 0)
  let y : mulLanguage.Term (Fin 1 ⊕ Unit) := Language.Term.var (Sum.inr ())
  let mulTerm : mulLanguage.Term (Fin 1 ⊕ Unit) := Language.Term.func mulLanguageOp ![x, y]
  have hEq : (∅ : Set ℕ).Definable mulLanguage
      {v : (Fin 1 ⊕ Unit) → ℕ | mulTerm.realize v = x.realize v} :=
    Set.DefinableFun.ofPred_eq mulTerm.definableFun_realize x.definableFun_realize
  convert hEq.forall_of_finite using 1
  ext w
  simp only [Set.mem_ofPred_eq, mulTerm, x, y, Language.Term.realize_func, mulLanguage_funMap_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Language.Term.realize_var, Sum.elim_inl,
    Sum.elim_inr]
  exact ⟨fun hw _ ↦ by simp [hw], fun hu ↦ by simpa using (hu fun _ ↦ 0).symm⟩

/-- In $\langle \mathbb{N}; \cdot, = \rangle$ with $0$ included, the $\emptyset$-definable
singleton $\{0\} \subseteq \mathbb{N}^1$ is not equal to any union of prime-power product sets
$\mathrm{Def}(\alpha_1, \ldots, \alpha_n; \alpha)$ over $\mathbb{N}^1$. -/
theorem not_exists_primePowProdUnion_eq_singleton_zero :
    (∅ : Set ℕ).Definable mulLanguage {w : Fin 1 → ℕ | w 0 = 0} ∧
      ¬ ∃ (m : ℕ) (ns : Fin m → ℕ)
          (αs : ∀ j : Fin m, Fin (ns j) → Set (Fin 1 → ℕ)) (α : Fin m → Set (Fin 1 → ℕ)),
        {w : Fin 1 → ℕ | w 0 = 0} =
          ⋃ j : Fin m, {w : Fin 1 → ℕ | ∃ (k : ℕ) (ps : Fin (ns j) → Nat.Primes)
            (qs : Fin k → Nat.Primes) (vs : Fin (ns j) → Fin 1 → ℕ) (us : Fin k → Fin 1 → ℕ),
            Function.Injective (Sum.elim ps qs) ∧ (∀ i, vs i ∈ αs j i) ∧ (∀ r, us r ∈ α j) ∧
            w = (∏ i, fun a ↦ (ps i : ℕ) ^ vs i a) * (∏ r, fun a ↦ (qs r : ℕ) ^ us r a)} := by
  refine ⟨definable_singleton_zero_in_nat_mul.1, ?_⟩
  rintro ⟨m, ns, αs, α, heq⟩
  have h0mem : (0 : Fin 1 → ℕ) ∈ {w : Fin 1 → ℕ | w 0 = 0} := rfl
  rw [heq] at h0mem
  obtain ⟨j, k, ps, qs, vs, us, _, _, _, hw⟩ := Set.mem_iUnion.mp h0mem
  have hpos₁ := definable_singleton_zero_in_nat_mul.2 (ns j) ps (fun i ↦ vs i 0)
  have hpos₂ := definable_singleton_zero_in_nat_mul.2 k qs (fun r ↦ us r 0)
  have h0val : (0 : Fin 1 → ℕ) 0 =
      (∏ i, (ps i : ℕ) ^ vs i 0) * (∏ r, (qs r : ℕ) ^ us r 0) := by
    simpa [Finset.prod_apply] using congrFun hw 0
  exact Nat.mul_ne_zero hpos₁.ne' hpos₂.ne' h0val.symm

end ZeroDomainDiscrepancy

/-! ## Section 2: Unconstrained $(0, 0) \in P$ in Literal Intersection `correct` Sets -/

section IntersectionCorrectSetDiscrepancy

/-- Literal transcription of the `correct` index-pair condition on
$P \subseteq (\{0\} \cup [n]) \times (\{0\} \cup [m])$, modeled via `Option (Fin n)` and
`Option (Fin m)` with `none` representing $0$, without excluding `(none, none) ∈ P`. -/
def IsLiteralCorrectSet {n m : ℕ} (P : Set (Option (Fin n) × Option (Fin m))) : Prop :=
  (∀ i : Fin n, ∃! j : Option (Fin m), (some i, j) ∈ P) ∧
    (∀ j : Fin m, ∃! i : Option (Fin n), (i, some j) ∈ P)

lemma isLiteralCorrectSet_def {n m : ℕ} (P : Set (Option (Fin n) × Option (Fin m))) :
    IsLiteralCorrectSet P =
      ((∀ i : Fin n, ∃! j : Option (Fin m), (some i, j) ∈ P) ∧
        (∀ j : Fin m, ∃! i : Option (Fin n), (i, some j) ∈ P)) := by rfl

@[simp, grind =] lemma isLiteralCorrectSet_iff {n m : ℕ}
    {P : Set (Option (Fin n) × Option (Fin m))} :
    IsLiteralCorrectSet P ↔
      (∀ i : Fin n, ∃! j : Option (Fin m), (some i, j) ∈ P) ∧
        (∀ j : Fin m, ∃! i : Option (Fin n), (i, some j) ∈ P) := by rfl

/-- Adjoining `(none, none)` to any relation $P$ leaves `IsLiteralCorrectSet` unchanged, showing
that membership of $(0, 0)$ is unconstrained by the literal `correct` condition. -/
theorem isLiteralCorrectSet_insert_none_none {n m : ℕ}
    {P : Set (Option (Fin n) × Option (Fin m))} :
    IsLiteralCorrectSet (insert (none, none) P) ↔ IsLiteralCorrectSet P := by
  simp only [isLiteralCorrectSet_iff, Set.mem_insert_iff, Prod.mk.injEq, reduceCtorEq, false_and,
    and_false, false_or]

/-- For $d = 1$, $n = m = 0$, and $\alpha = \beta = \{\mathbf{0}\}$, the singleton
$P = \{(\mathrm{none}, \mathrm{none})\}$ satisfies `IsLiteralCorrectSet P` while the corresponding
intersection clause $\alpha_0 \cap \beta_0 = \alpha \cap \beta$ contains $\mathbf{0}$, violating the
nonzero-clause requirement of skolemian representations. -/
theorem literalCorrect_singleton_none_none_violates_zero_notMem :
    IsSemilinearSet ({(0 : Fin 1 → ℕ)} : Set (Fin 1 → ℕ)) ∧
      (0 : Fin 1 → ℕ) ∈ ({(0 : Fin 1 → ℕ)} : Set (Fin 1 → ℕ)) ∧
      IsSkolemian (skolemDef Fin.elim0 ({(0 : Fin 1 → ℕ)} : Set (Fin 1 → ℕ))) ∧
      IsLiteralCorrectSet ({(none, none)} : Set (Option (Fin 0) × Option (Fin 0))) ∧
      ∃ p ∈ ({(none, none)} : Set (Option (Fin 0) × Option (Fin 0))),
        (0 : Fin 1 → ℕ) ∈
          Option.elim p.1 ({(0 : Fin 1 → ℕ)} : Set (Fin 1 → ℕ)) Fin.elim0 ∩
            Option.elim p.2 ({(0 : Fin 1 → ℕ)} : Set (Fin 1 → ℕ)) Fin.elim0 :=
  ⟨IsSemilinearSet.singleton 0, Set.mem_singleton 0,
    IsSkolemian.of_skolemDef (fun i ↦ i.elim0) (IsSemilinearSet.singleton 0)
      (Set.mem_singleton 0) (fun i ↦ i.elim0),
    ⟨fun i ↦ i.elim0, fun j ↦ j.elim0⟩, (none, none), Set.mem_singleton _,
    ⟨Set.mem_singleton 0, Set.mem_singleton 0⟩⟩

end IntersectionCorrectSetDiscrepancy

/-! ## Section 3: Coordinate Projection of a Skolemian Set Need Not Be Skolemian -/

section ProjectionSkolemianDiscrepancy

/-- The nonzero exponent clause $\alpha_1 = \{(1, 0), (1, 1)\} \subseteq \mathbb{N}^2$ for the
projection counterexample. -/
def errataAlpha1 : Set (Fin 2 → ℕ) := {![1, 0], ![1, 1]}

lemma errataAlpha1_def : errataAlpha1 = {![1, 0], ![1, 1]} := by rfl

@[simp, grind =] lemma mem_errataAlpha1_iff {v : Fin 2 → ℕ} :
    v ∈ errataAlpha1 ↔ v = ![1, 0] ∨ v = ![1, 1] := by
  rw [errataAlpha1_def, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The default exponent clause $\alpha = \{(0, 0)\} \subseteq \mathbb{N}^2$ for the projection
counterexample. -/
def errataAlpha : Set (Fin 2 → ℕ) := {![0, 0]}

lemma errataAlpha_def : errataAlpha = {![0, 0]} := by rfl

lemma errataAlpha_eq_singleton_zero : errataAlpha = {(0 : Fin 2 → ℕ)} := by
  have h0 : (![0, 0] : Fin 2 → ℕ) = 0 := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  rw [errataAlpha_def, h0]

@[simp, grind =] lemma mem_errataAlpha_iff {v : Fin 2 → ℕ} :
    v ∈ errataAlpha ↔ v = 0 := by rw [errataAlpha_eq_singleton_zero, Set.mem_singleton_iff]

/-- The explicit skolemian set $S = \mathrm{Def}(\alpha_1; \alpha) \subseteq (\mathbb{N}_+)^2$
consisting of pairs $(p, 1)$ and $(p, p)$ for primes $p \in \mathbb{P}$. -/
def errataProjSourceSet : Set (Fin 2 → ℕ+) := skolemDef ![errataAlpha1] errataAlpha

lemma errataProjSourceSet_def :
    errataProjSourceSet = skolemDef ![errataAlpha1] errataAlpha := by rfl

private lemma prime_toPNat (p : Nat.Primes) : p.toPNat.Prime := p.prop

private lemma mem_skolemDef_singleton_zero_iff {d : ℕ} {α₁ : Set (Fin d → ℕ)} {w : Fin d → ℕ+} :
    w ∈ skolemDef ![α₁] {(0 : Fin d → ℕ)} ↔
      ∃ (p : Nat.Primes) (u : Fin d → ℕ), u ∈ α₁ ∧ w = primePowVec p u := by
  rw [mem_skolemDef_iff_valVec_all (Set.mem_singleton 0)]
  constructor
  · rintro ⟨ps, -, hvs, h0⟩
    refine ⟨ps 0, valVec (ps 0) w, by simpa using hvs 0, ?_⟩
    rw [vec_eq_iff_forall_valVec_eq]
    intro q
    by_cases hq : q = ps 0
    · subst hq; simp
    · have hnot : q ∉ Set.range ps := fun ⟨i, hi⟩ ↦ hq (hi ▸ congrArg ps (Subsingleton.elim i 0))
      rw [Set.mem_singleton_iff.mp (h0 q hnot), valVec_primePowVec_ne hq]
  · rintro ⟨p, u, hu, rfl⟩
    refine ⟨fun _ ↦ p, fun i j _ ↦ Subsingleton.elim i j, fun i ↦ ?_, fun q hq ↦ ?_⟩
    · rw [Subsingleton.elim i 0]; simpa using hu
    · simp [show q ≠ p from fun h ↦ hq ⟨0, h.symm⟩]

/-- The source set `errataProjSourceSet` is skolemian: both $\alpha_1$ and $\alpha$ are finite
(hence semilinear), $\mathbf{0} \in \alpha$, and $\mathbf{0} \notin \alpha_1$. -/
theorem isSkolemian_errataProjSourceSet : IsSkolemian errataProjSourceSet := by
  rw [errataProjSourceSet_def]
  refine IsSkolemian.of_skolemDef (fun i ↦ ?_) ?_ (mem_errataAlpha_iff.mpr rfl) (fun i h0 ↦ ?_)
  · rw [Subsingleton.elim i 0, errataAlpha1_def]; exact IsSemilinearSet.of_finite (by simp)
  · rw [errataAlpha_eq_singleton_zero]; exact IsSemilinearSet.singleton 0
  · rw [Subsingleton.elim i 0] at h0
    rcases mem_errataAlpha1_iff.mp h0 with h | h <;> exact Nat.zero_ne_one (congrFun h 0)

/-- Projecting away coordinate $0$ from `errataAlpha1` produces a clause containing $\mathbf{0}$,
violating the nonzero-clause condition required of skolemian representations. -/
theorem zero_mem_projSet_errataAlpha1 : (0 : Fin 1 → ℕ) ∈ projSet (0 : Fin 2) errataAlpha1 :=
  mem_projSet_iff.mpr ⟨![1, 0], mem_errataAlpha1_iff.mpr (Or.inl rfl),
    funext fun i ↦ by rw [Subsingleton.elim i 0, projVec_apply]; rfl⟩

/-- Projecting away coordinate $0$ from `errataProjSourceSet` yields
$\{w \in (\mathbb{N}_+)^1 \mid w(0) = 1 \vee \mathrm{Prime}(w(0))\}$. -/
theorem projSet_errataProjSourceSet_eq :
    projSet (0 : Fin 2) errataProjSourceSet = {w : Fin 1 → ℕ+ | w 0 = 1 ∨ (w 0).Prime} := by
  ext w
  rw [mem_projSet_iff, errataProjSourceSet_def, errataAlpha_eq_singleton_zero, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨p, u, hu, rfl⟩ := mem_skolemDef_singleton_zero_iff.mp hv
    rcases mem_errataAlpha1_iff.mp hu with rfl | rfl
    · left; simp [projVec_apply]
    · right; simpa [projVec_apply] using prime_toPNat p
  · rintro (hw1 | hwp)
    · let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
      refine ⟨primePowVec p₂ ![1, 0], mem_skolemDef_singleton_zero_iff.mpr
        ⟨p₂, ![1, 0], mem_errataAlpha1_iff.mpr (Or.inl rfl), rfl⟩, ?_⟩
      ext i; rw [Subsingleton.elim i 0, hw1]; simp [projVec_apply]
    · let p : Nat.Primes := ⟨(w 0 : ℕ), hwp⟩
      have hp_coe : p.toPNat = w 0 := Subtype.ext rfl
      refine ⟨primePowVec p ![1, 1], mem_skolemDef_singleton_zero_iff.mpr
        ⟨p, ![1, 1], mem_errataAlpha1_iff.mpr (Or.inr rfl), rfl⟩, ?_⟩
      ext i; rw [Subsingleton.elim i 0]; simp [projVec_apply, hp_coe]

private lemma not_prime_six_pnat : ¬ (6 : ℕ+).Prime := fun h6 ↦ by
  rcases (PNat.dvd_prime (m := 2) h6).mp ⟨3, rfl⟩ with h | h <;>
    exact absurd (congrArg PNat.val h) (by decide)

/-- The coordinate projection `projSet 0 errataProjSourceSet` is not skolemian under any choice of
semilinear clauses. -/
theorem not_isSkolemian_projSet_errataProjSourceSet :
    ¬ IsSkolemian (projSet (0 : Fin 2) errataProjSourceSet) := by
  rw [projSet_errataProjSourceSet_eq, isSkolemian_iff]
  rintro ⟨n, γs, γ, -, -, h0γ, h0γs, hEq⟩
  have hmem_iff : ∀ w : Fin 1 → ℕ+, (w 0 = 1 ∨ (w 0).Prime) ↔ w ∈ skolemDef γs γ := fun w ↦ by
    simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp hEq w
  cases n with
  | succ k =>
    obtain ⟨ps, -, hvs, -⟩ := (mem_skolemDef_iff_valVec_all h0γ).mp ((hmem_iff 1).mp (Or.inl rfl))
    exact h0γs 0 (by simpa using hvs 0)
  | zero =>
    have hzero_mem : ∀ w : Fin 1 → ℕ+, w ∈ skolemDef γs γ ↔ ∀ q : Nat.Primes, valVec q w ∈ γ :=
      fun w ↦ by
        rw [mem_skolemDef_iff_valVec_all h0γ]
        exact ⟨fun ⟨_, _, _, hq⟩ q ↦ hq q (fun ⟨i, _⟩ ↦ i.elim0),
          fun hq ↦ ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun q _ ↦ hq q⟩⟩
    let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
    let p₃ : Nat.Primes := ⟨3, Nat.prime_three⟩
    have hp₂_coe : p₂.toPNat = 2 := Subtype.ext rfl
    have hp₃_coe : p₃.toPNat = 3 := Subtype.ext rfl
    have hp₂₃ : p₂ ≠ p₃ := fun h ↦ by have hval : (2 : ℕ) = 3 := congrArg Subtype.val h; omega
    have hw₂ : (primePowVec p₂ ![1] : Fin 1 → ℕ+) ∈ skolemDef γs γ :=
      (hmem_iff _).mp (Or.inr (by simpa [hp₂_coe] using PNat.prime_two))
    have h1γ : (![1] : Fin 1 → ℕ) ∈ γ := by simpa using (hzero_mem _).mp hw₂ p₂
    let w₆ : Fin 1 → ℕ+ := primePowVec p₂ ![1] * primePowVec p₃ ![1]
    have hw₆_mem : w₆ ∈ skolemDef γs γ := (hzero_mem w₆).mpr fun q ↦ by
      simp only [w₆, valVec_mul]
      by_cases hq₂ : q = p₂
      · subst hq₂; simpa [valVec_primePowVec_ne hp₂₃] using h1γ
      · by_cases hq₃ : q = p₃
        · subst hq₃; simpa [valVec_primePowVec_ne hp₂₃.symm] using h1γ
        · simpa [valVec_primePowVec_ne hq₂, valVec_primePowVec_ne hq₃] using h0γ
    have hw₆_val : w₆ 0 = (6 : ℕ+) := by
      simp only [w₆, Pi.mul_apply, primePowVec_apply, Matrix.cons_val_zero, pow_one,
        hp₂_coe, hp₃_coe]; rfl
    rcases (hmem_iff w₆).mpr hw₆_mem with h1 | hp
    · rw [hw₆_val] at h1; exact absurd (congrArg PNat.val h1) (by decide)
    · rw [hw₆_val] at hp; exact not_prime_six_pnat hp

/-- Although not skolemian, `projSet 0 errataProjSourceSet` is semiskolemian as the union of the
skolemian singleton $\mathrm{Def}(; \{\mathbf{0}\}) = \{1\}$ and the skolemian prime set
$\mathrm{Def}(\{(1)\}; \{\mathbf{0}\}) = \mathbb{P}$. -/
theorem isSemiskolemian_projSet_errataProjSourceSet :
    IsSemiskolemian (projSet (0 : Fin 2) errataProjSourceSet) := by
  rw [projSet_errataProjSourceSet_eq]
  have hsplit : {w : Fin 1 → ℕ+ | w 0 = 1 ∨ (w 0).Prime} =
      skolemDefZero {(0 : Fin 1 → ℕ)} ∪ skolemDef ![{![1]}] {(0 : Fin 1 → ℕ)} := by
    ext w
    rw [Set.mem_ofPred_eq, Set.mem_union, mem_skolemDefZero_iff (Set.mem_singleton 0),
      mem_skolemDef_singleton_zero_iff]
    refine or_congr ?_ ?_
    · refine ⟨fun hw1 q ↦ ?_, fun hq ↦ ?_⟩
      · have hw : w = 1 := funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hw1
        simp [hw]
      · have hw : w = 1 := (vec_eq_iff_forall_valVec_eq w 1).mpr fun q ↦ by
          simpa using Set.mem_singleton_iff.mp (hq q)
        exact congrFun hw 0
    · refine ⟨fun hwp ↦ ?_, ?_⟩
      · let p : Nat.Primes := ⟨(w 0 : ℕ), hwp⟩
        have hp_coe : p.toPNat = w 0 := Subtype.ext rfl
        refine ⟨p, ![1], Set.mem_singleton _, funext fun i ↦ ?_⟩
        rw [Subsingleton.elim i 0]; simp [hp_coe]
      · rintro ⟨p, u, hu, rfl⟩
        rw [Set.mem_singleton_iff.mp hu]; simpa using prime_toPNat p
  rw [hsplit]
  refine IsSemiskolemian.union
    (isSkolemian_skolemDefZero (IsSemilinearSet.singleton 0) (Set.mem_singleton 0)).isSemiskolemian
    (IsSkolemian.of_skolemDef (fun i ↦ ?_) (IsSemilinearSet.singleton 0)
      (Set.mem_singleton 0) (fun i h0 ↦ ?_)).isSemiskolemian
  · rw [Subsingleton.elim i 0]; exact IsSemilinearSet.singleton ![1]
  · rw [Subsingleton.elim i 0, Matrix.cons_val_zero, Set.mem_singleton_iff] at h0
    exact Nat.zero_ne_one (congrFun h0 0)

end ProjectionSkolemianDiscrepancy

end Papers.arxiv_2510_02062
