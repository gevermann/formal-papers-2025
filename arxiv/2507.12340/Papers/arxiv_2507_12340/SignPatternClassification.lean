module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erick Ross, "Dimension sequences of modular
   forms", arXiv:2507.12340 (v1), https://arxiv.org/abs/2507.12340, DOI:
   https://doi.org/10.1007/s40993-025-00659-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12340.PeriodicReductions

/-!
# Classification of Surjective Weight-Indexed Sign-Pattern Dimension Sequences

Formalizes the prime sign sequence representation, the 30-entry sporadic newspace sign-pattern
table (Table 5.3), the squarefree density-bound level reductions, and the
complete classification of surjective weight-indexed full-space and newspace sign-pattern
dimension sequences (Theorem 1.3) from Section 5 of Erick Ross, *Dimension
sequences of modular forms* (`arXiv:2507.12340v1`, `main.tex`,
lines 160–170, 428–515), under standard Lean axioms via Shimura's dimension theorem
(`PaperLib.ModularForm.finrank_cuspForm_gamma0`) and the Atkin–Lehner trace theorem
(`PaperLib.ModularForm.trace_normalizedAtkinLehnerOperatorCusp_of_squarefree`).

## Main declarations

- **Sorted prime sign sequences and sporadic table (Table 5.3)**:
  `Papers.arxiv_2507_12340.lookupPrimeSign`, `Papers.arxiv_2507_12340.sortedFinsetList`,
  `Papers.arxiv_2507_12340.primeSignList` (`primeSignList_def`, `length_primeSignList`,
  `mem_primeSignList`, `lookupPrimeSign_primeSignList`, `primeSignList_injective`),
  `Papers.arxiv_2507_12340.ofPrimeSignList` (`ofPrimeSignList_apply_prime`,
  `primeSignList_ofPrimeSignList`, `ofPrimeSignList_thirty_neg_pos_pos`),
  `Papers.arxiv_2507_12340.equivPrimeSignList` (`equivPrimeSignList_apply`,
  `equivPrimeSignList_symm_apply`, `exists_primeSignList_eq_iff`),
  `Papers.arxiv_2507_12340.signOfPrimeSignList`,
  `Papers.arxiv_2507_12340.fastSignPatternDimNat_eq_of_primeSignList`,
  `Papers.arxiv_2507_12340.fastNewSignPatternDimNat_eq_of_primeSignList`,
  `Papers.arxiv_2507_12340.sporadicNewSignPatterns` (`sporadicNewSignPatterns_def`,
  `card_sporadicNewSignPatterns`).
- **Squarefree density-bound reductions and classification (Theorem 1.3)**:
  `Papers.arxiv_2507_12340.gamma0Psi_le_six_mul_two_pow_iff`,
  `Papers.arxiv_2507_12340.gamma0Psi_eq_six_mul_two_pow_iff`,
  `Papers.arxiv_2507_12340.gamma0PsiNew_le_six_mul_two_pow_iff`,
  `Papers.arxiv_2507_12340.forall_exists_finrank_cuspFormsSignPattern_iff`,
  `Papers.arxiv_2507_12340.forall_exists_finrank_cuspFormsNewSignPattern_iff`,
  `Papers.arxiv_2507_12340.forall_exists_finrank_cuspFormsSignPattern_and_new_iff`.

## Source correspondence

- Prime sign sequence shorthand (`arXiv:2507.12340v1`, line 160) and
  Table 5.3 (lines 489–514): `Papers.arxiv_2507_12340.primeSignList`,
  `Papers.arxiv_2507_12340.equivPrimeSignList`,
  `Papers.arxiv_2507_12340.ofPrimeSignList_thirty_neg_pos_pos`,
  `Papers.arxiv_2507_12340.sporadicNewSignPatterns` (`card_sporadicNewSignPatterns`).
- Theorem 1.3 (`arXiv:2507.12340v1`, lines 161–169, 467–485):
  `Papers.arxiv_2507_12340.gamma0Psi_le_six_mul_two_pow_iff`,
  `Papers.arxiv_2507_12340.gamma0PsiNew_le_six_mul_two_pow_iff`,
  `Papers.arxiv_2507_12340.forall_exists_finrank_cuspFormsSignPattern_iff`,
  `Papers.arxiv_2507_12340.forall_exists_finrank_cuspFormsNewSignPattern_iff`,
  `Papers.arxiv_2507_12340.forall_exists_finrank_cuspFormsSignPattern_and_new_iff`.
-/

public section

namespace Papers.arxiv_2507_12340

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup ModularForm PaperLib.ModularForm
  UpperHalfPlane
open scoped MatrixGroups ModularForm

/-! ### 1. Sorted prime sign sequences and sporadic sign-pattern table -/

section PrimeSignList

/-- Look up the sign associated to `q` along parallel lists of primes and signs, defaulting to
`1` outside the list. -/
@[expose] def lookupPrimeSign : List ℕ → List ℤ → ℕ → ℤ
  | p :: ps, x :: xs, q => if q = p then x else lookupPrimeSign ps xs q
  | _, _, _ => 1

/-- Cons-cell evaluation of `lookupPrimeSign`. -/
@[simp, grind =] theorem lookupPrimeSign_cons_cons (p : ℕ) (ps : List ℕ) (x : ℤ) (xs : List ℤ)
    (q : ℕ) :
    lookupPrimeSign (p :: ps) (x :: xs) q = if q = p then x else lookupPrimeSign ps xs q := rfl

private lemma lookupPrimeSign_map (ps : List ℕ) (f : ℕ → ℤ) {q : ℕ} (hq : q ∈ ps) :
    lookupPrimeSign ps (ps.map f) q = f q := by
  induction ps with
  | nil => cases hq
  | cons p ps ih =>
    rw [List.map_cons, lookupPrimeSign_cons_cons]; by_cases hqp : q = p
    · rw [ite_eq_left hqp, hqp]
    · rw [ite_eq_right hqp]; exact ih (List.mem_of_ne_of_mem hqp hq)

private lemma map_lookupPrimeSign {ps : List ℕ} (hnd : ps.Nodup) :
    ∀ {l : List ℤ}, l.length = ps.length → ps.map (lookupPrimeSign ps l) = l := by
  induction ps with
  | nil => intro _ hl; exact (List.eq_nil_of_length_eq_zero hl).symm
  | cons p ps ih =>
    intro l hl; rcases l with _ | ⟨x, xs⟩; · simp at hl
    obtain ⟨hp_not_mem, hnd_ps⟩ := List.nodup_cons.mp hnd
    rw [List.length_cons, List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [List.map_cons, lookupPrimeSign_cons_cons, ite_eq_left rfl]; congr 1
    rw [List.map_congr_left fun q hq ↦ by
      rw [lookupPrimeSign_cons_cons, ite_eq_right (ne_of_mem_of_not_mem hq hp_not_mem)]]
    exact ih hnd_ps hl

private lemma lookupPrimeSign_mem_pair (ps : List ℕ) {l : List ℤ}
    (hl : ∀ x ∈ l, x = 1 ∨ x = -1) (q : ℕ) :
    lookupPrimeSign ps l q = 1 ∨ lookupPrimeSign ps l q = -1 := by
  induction ps generalizing l with
  | nil => exact Or.inl rfl
  | cons _ _ ih =>
    rcases l with _ | ⟨x, xs⟩; · exact Or.inl rfl
    rw [lookupPrimeSign_cons_cons]; split_ifs
    · exact hl x List.mem_cons_self
    · exact ih (fun y hy ↦ hl y (List.mem_cons_of_mem x hy))

/-- Kernel-computable increasing list of elements of `s : Finset ℕ` bounded by `N`. -/
@[expose] def sortedFinsetList (N : ℕ) (s : Finset ℕ) : List ℕ :=
  (List.range (N + 1)).filter (· ∈ s)

/-- Defining equation for `sortedFinsetList`. -/
theorem sortedFinsetList_def (N : ℕ) (s : Finset ℕ) :
    sortedFinsetList N s = (List.range (N + 1)).filter (· ∈ s) := rfl

private lemma sortedFinsetList_nodup (N : ℕ) (s : Finset ℕ) : (sortedFinsetList N s).Nodup :=
  (List.nodup_range (n := N + 1)).filter _

private lemma sortedFinsetList_toFinset {N : ℕ} {s : Finset ℕ} (hle : ∀ x ∈ s, x ≤ N) :
    (sortedFinsetList N s).toFinset = s := by
  ext x; simp only [sortedFinsetList_def, List.mem_toFinset, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  exact ⟨fun h ↦ h.2, fun hx ↦ ⟨Nat.lt_succ_of_le (hle x hx), hx⟩⟩

private lemma sortedFinsetList_eq_sort {N : ℕ} {s : Finset ℕ} (hle : ∀ x ∈ s, x ≤ N) :
    sortedFinsetList N s = s.sort (· ≤ ·) := by
  have hpw : (sortedFinsetList N s).Pairwise (· ≤ ·) :=
    ((List.sortedLT_range (N + 1)).sortedLE.pairwise).filter _
  have hsort := (List.toFinset_sort (· ≤ ·) (sortedFinsetList_nodup N s)).mpr hpw
  rwa [sortedFinsetList_toFinset hle, eq_comm] at hsort

/-- The sign sequence $[\sigma(p_1), \ldots, \sigma(p_t)]$ of an Atkin–Lehner sign pattern
$\sigma$ at level $N$, ordered along the increasing prime factors $p_1 < \cdots < p_t$ of $N$. -/
@[expose] def primeSignList {N : ℕ} (σ : AtkinLehnerSignPattern N) : List ℤ :=
  (N.primeFactors.sort (· ≤ ·)).map σ

/-- Defining equation for `primeSignList`. -/
theorem primeSignList_def {N : ℕ} (σ : AtkinLehnerSignPattern N) :
    primeSignList σ = (N.primeFactors.sort (· ≤ ·)).map σ := rfl

/-- The length of `primeSignList σ` equals $\omega(N) = \#\mathrm{primeFactors}(N)$. -/
@[simp, grind =] theorem length_primeSignList {N : ℕ} (σ : AtkinLehnerSignPattern N) :
    (primeSignList σ).length = N.primeFactors.card := by
  rw [primeSignList_def, List.length_map, Finset.length_sort]

/-- Every entry of `primeSignList σ` lies in $\{1, -1\}$. -/
theorem mem_primeSignList {N : ℕ} (σ : AtkinLehnerSignPattern N) {x : ℤ}
    (hx : x ∈ primeSignList σ) : x = 1 ∨ x = -1 := by
  rw [primeSignList_def, List.mem_map] at hx; obtain ⟨p, hp, rfl⟩ := hx; rw [Finset.mem_sort] at hp
  exact σ.map_prime_mem (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

/-- `lookupPrimeSign` along `N.primeFactors.sort (· ≤ ·)` recovers `σ p` for $p \mid N$ prime. -/
theorem lookupPrimeSign_primeSignList {N : ℕ} (σ : AtkinLehnerSignPattern N) {p : ℕ}
    (hp : p ∈ N.primeFactors) :
    lookupPrimeSign (N.primeFactors.sort (· ≤ ·)) (primeSignList σ) p = σ p :=
  lookupPrimeSign_map _ σ ((Finset.mem_sort (· ≤ ·)).mpr hp)

/-- At squarefree level $N$, `primeSignList` uniquely determines `σ`. -/
theorem primeSignList_injective {N : ℕ} (hsq : Squarefree N) :
    Function.Injective (@primeSignList N) := fun σ₁ σ₂ h ↦
  AtkinLehnerSignPattern.ext_prime hsq fun p hp hpN ↦ by
    have hp_mem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpN, hsq.ne_zero⟩
    rw [← lookupPrimeSign_primeSignList σ₁ hp_mem, ← lookupPrimeSign_primeSignList σ₂ hp_mem, h]

/-- Construct an Atkin–Lehner sign pattern at squarefree level $N$ from signs along sorted prime
factors of $N$. -/
def ofPrimeSignList {N : ℕ} (hsq : Squarefree N) (l : List ℤ) (hl : ∀ x ∈ l, x = 1 ∨ x = -1) :
    AtkinLehnerSignPattern N :=
  AtkinLehnerSignPattern.ofPrimeSigns hsq fun p ↦ ⟨lookupPrimeSign (N.primeFactors.sort (· ≤ ·)) l
    p.1, by rcases lookupPrimeSign_mem_pair (N.primeFactors.sort (· ≤ ·)) hl p.1 with h | h <;>
      simp [h]⟩

/-- Evaluation of `ofPrimeSignList hsq l hl` at any prime factor $p$ of $N$. -/
@[simp] theorem ofPrimeSignList_apply_prime {N : ℕ} (hsq : Squarefree N) (l : List ℤ)
    (hl : ∀ x ∈ l, x = 1 ∨ x = -1) {p : ℕ} (hp : p ∈ N.primeFactors) :
    ofPrimeSignList hsq l hl p = lookupPrimeSign (N.primeFactors.sort (· ≤ ·)) l p :=
  AtkinLehnerSignPattern.ofPrimeSigns_apply_prime hsq _ ⟨p, hp⟩

/-- `primeSignList` recovers `l` when `l` has length $\omega(N)$ and entries in $\{1, -1\}$. -/
@[simp] theorem primeSignList_ofPrimeSignList {N : ℕ} (hsq : Squarefree N) (l : List ℤ)
    (hl_len : l.length = N.primeFactors.card) (hl : ∀ x ∈ l, x = 1 ∨ x = -1) :
    primeSignList (ofPrimeSignList hsq l hl) = l := by
  rw [primeSignList_def, List.map_congr_left fun p hp ↦
    ofPrimeSignList_apply_prime hsq l hl ((Finset.mem_sort (· ≤ ·)).mp hp)]
  exact map_lookupPrimeSign (N.primeFactors.sort_nodup (· ≤ ·))
    (hl_len.trans (N.primeFactors.length_sort (· ≤ ·)).symm)

/-- Concrete verification of the prime sign sequence shorthand at squarefree level $N = 30$: the
sign pattern constructed from $[-1, 1, 1]$ maps $2 \mapsto -1$, $3 \mapsto 1$, $5 \mapsto 1$ and
has `primeSignList` equal to $[-1, 1, 1]$. -/
theorem ofPrimeSignList_thirty_neg_pos_pos (hsq : Squarefree 30) :
    ofPrimeSignList hsq [-1, 1, 1] (by decide) 2 = -1 ∧
      ofPrimeSignList hsq [-1, 1, 1] (by decide) 3 = 1 ∧
      ofPrimeSignList hsq [-1, 1, 1] (by decide) 5 = 1 ∧
      primeSignList (ofPrimeSignList hsq [-1, 1, 1] (by decide)) = [-1, 1, 1] := by
  have hsort : (30 : ℕ).primeFactors.sort (· ≤ ·) = [2, 3, 5] := by
    rw [← sortedFinsetList_eq_sort fun _ hp ↦ Nat.le_of_mem_primeFactors hp]; decide +kernel
  refine ⟨?_, ?_, ?_, primeSignList_ofPrimeSignList hsq [-1, 1, 1] (by decide +kernel) (by decide)⟩
  · rw [ofPrimeSignList_apply_prime hsq _ _ (by decide +kernel), hsort]; rfl
  · rw [ofPrimeSignList_apply_prime hsq _ _ (by decide +kernel), hsort]; rfl
  · rw [ofPrimeSignList_apply_prime hsq _ _ (by decide +kernel), hsort]; rfl

/-- Explicit bijection between `AtkinLehnerSignPattern N` at squarefree level $N$ and lists of
signs in $\{1, -1\}$ of length $\omega(N)$. -/
def equivPrimeSignList {N : ℕ} (hsq : Squarefree N) :
    AtkinLehnerSignPattern N ≃
      {l : List ℤ // l.length = N.primeFactors.card ∧ ∀ x ∈ l, x = 1 ∨ x = -1} where
  toFun σ := ⟨primeSignList σ, length_primeSignList σ, fun _ hx ↦ mem_primeSignList σ hx⟩
  invFun l := ofPrimeSignList hsq l.1 l.2.2
  left_inv σ := primeSignList_injective hsq (primeSignList_ofPrimeSignList hsq (primeSignList σ)
    (length_primeSignList σ) fun _ hx ↦ mem_primeSignList σ hx)
  right_inv l := Subtype.ext (primeSignList_ofPrimeSignList hsq l.1 l.2.1 l.2.2)

/-- Forward evaluation of `equivPrimeSignList`. -/
@[simp] theorem equivPrimeSignList_apply {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) :
    (equivPrimeSignList hsq σ : List ℤ) = primeSignList σ := by rfl

/-- Inverse evaluation of `equivPrimeSignList`. -/
@[simp] theorem equivPrimeSignList_symm_apply {N : ℕ} (hsq : Squarefree N)
    (l : {l : List ℤ // l.length = N.primeFactors.card ∧ ∀ x ∈ l, x = 1 ∨ x = -1}) :
    (equivPrimeSignList hsq).symm l = ofPrimeSignList hsq l.1 l.2.2 := by rfl

/-- Characterization of the sorted prime sign lists arising from Atkin–Lehner sign patterns at
squarefree level $N$. -/
theorem exists_primeSignList_eq_iff {N : ℕ} (hsq : Squarefree N) (l : List ℤ) :
    (∃ σ : AtkinLehnerSignPattern N, primeSignList σ = l) ↔
      l.length = N.primeFactors.card ∧ ∀ x ∈ l, x = 1 ∨ x = -1 :=
  ⟨fun ⟨σ, hσ⟩ ↦ hσ ▸ ⟨length_primeSignList σ, fun _ hx ↦ mem_primeSignList σ hx⟩,
    fun ⟨hlen, hmem⟩ ↦ ⟨ofPrimeSignList hsq l hmem, primeSignList_ofPrimeSignList hsq l hlen hmem⟩⟩

/-- Kernel-computable multiplicative extension of a prime sign list `l` at level `N` to divisors
`d` via products over `d.primeFactors`. -/
@[expose] def signOfPrimeSignList (N : ℕ) (l : List ℤ) (d : ℕ) : ℤ :=
  ∏ p ∈ d.primeFactors, lookupPrimeSign (sortedFinsetList N N.primeFactors) l p

/-- Defining equation for `signOfPrimeSignList`. -/
theorem signOfPrimeSignList_def (N : ℕ) (l : List ℤ) (d : ℕ) : signOfPrimeSignList N l d =
    ∏ p ∈ d.primeFactors, lookupPrimeSign (sortedFinsetList N N.primeFactors) l p := rfl

private lemma lookup_sortedFinsetList_eq {N : ℕ} (σ : AtkinLehnerSignPattern N) {p : ℕ}
    (hp : p ∈ N.primeFactors) :
    σ p = lookupPrimeSign (sortedFinsetList N N.primeFactors) (primeSignList σ) p := by
  rw [sortedFinsetList_eq_sort fun _ hq ↦ Nat.le_of_mem_primeFactors hq,
    lookupPrimeSign_primeSignList σ hp]

/-- Rewrites `fastSignPatternDimNat N σ k` in terms of `primeSignList σ`. -/
theorem fastSignPatternDimNat_eq_of_primeSignList {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) (k : ℕ) : fastSignPatternDimNat N σ k =
      fastSignPatternDimNat N (signOfPrimeSignList N (primeSignList σ)) k :=
  fastSignPatternDimNat_eq_of_primeFactors hsq σ (fun _ hp ↦ lookup_sortedFinsetList_eq σ hp) k

/-- Rewrites `fastNewSignPatternDimNat N σ k` in terms of `primeSignList σ`. -/
theorem fastNewSignPatternDimNat_eq_of_primeSignList {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) (k : ℕ) : fastNewSignPatternDimNat N σ k =
      fastNewSignPatternDimNat N (signOfPrimeSignList N (primeSignList σ)) k :=
  fastNewSignPatternDimNat_eq_of_primeFactors hsq σ (fun _ hp ↦ lookup_sortedFinsetList_eq σ hp) k

/-- The 30 sporadic pairs $(N, [\sigma(p_1), \ldots, \sigma(p_t)])$ for which the newspace
sign-pattern dimension sequence $\{\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}, \sigma}(\Gamma_0(N))\}$
attains every natural number outside the 17 levels where all sign patterns succeed. -/
@[expose] def sporadicNewSignPatterns : Finset (ℕ × List ℤ) :=
  {(11, [1]), (22, [1, 1]), (22, [-1, 1]), (22, [1, -1]), (33, [-1, 1]), (34, [1, 1]),
   (34, [1, -1]), (38, [1, 1]), (38, [-1, 1]), (102, [1, 1, 1]), (102, [-1, -1, 1]),
   (102, [1, -1, -1]), (102, [-1, -1, -1]), (110, [1, 1, 1]), (110, [-1, -1, 1]),
   (110, [-1, 1, -1]), (110, [1, -1, -1]), (114, [1, 1, 1]), (114, [1, -1, 1]),
   (114, [-1, -1, 1]), (114, [1, 1, -1]), (114, [-1, 1, -1]), (114, [1, -1, -1]),
   (330, [1, -1, 1, 1]), (330, [-1, -1, 1, 1]), (330, [1, -1, -1, 1]), (330, [-1, -1, -1, 1]),
   (330, [1, -1, 1, -1]), (330, [-1, -1, 1, -1]), (330, [1, -1, -1, -1])}

/-- Defining equation for `sporadicNewSignPatterns`. -/
theorem sporadicNewSignPatterns_def : sporadicNewSignPatterns =
    {(11, [1]), (22, [1, 1]), (22, [-1, 1]), (22, [1, -1]), (33, [-1, 1]), (34, [1, 1]),
     (34, [1, -1]), (38, [1, 1]), (38, [-1, 1]), (102, [1, 1, 1]), (102, [-1, -1, 1]),
     (102, [1, -1, -1]), (102, [-1, -1, -1]), (110, [1, 1, 1]), (110, [-1, -1, 1]),
     (110, [-1, 1, -1]), (110, [1, -1, -1]), (114, [1, 1, 1]), (114, [1, -1, 1]),
     (114, [-1, -1, 1]), (114, [1, 1, -1]), (114, [-1, 1, -1]), (114, [1, -1, -1]),
     (330, [1, -1, 1, 1]), (330, [-1, -1, 1, 1]), (330, [1, -1, -1, 1]), (330, [-1, -1, -1, 1]),
     (330, [1, -1, 1, -1]), (330, [-1, -1, 1, -1]), (330, [1, -1, -1, -1])} := rfl

/-- `sporadicNewSignPatterns` contains exactly 30 pairs. -/
@[simp] theorem card_sporadicNewSignPatterns : sporadicNewSignPatterns.card = 30 := by
  decide +kernel

end PrimeSignList

/-! ### 2. Squarefree density-bound level reductions -/

section LevelReductions

private lemma factorization_eq_one_of_squarefree {N p : ℕ} (hsq : Squarefree N)
    (hp : p ∈ N.primeFactors) : N.factorization p = 1 := by
  have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hsq.ne_zero
    (Nat.dvd_of_mem_primeFactors hp)
  have hle := (Nat.squarefree_iff_factorization_le_one hsq.ne_zero).mp hsq p; omega

private lemma gamma0Psi_eq_prod_of_squarefree {N : ℕ} (hsq : Squarefree N) :
    gamma0Psi N = ∏ p ∈ N.primeFactors, (p + 1) := by
  rw [gamma0Psi_def, ite_eq_right hsq.ne_zero]
  exact Finset.prod_congr rfl fun p hp ↦ by
    rw [factorization_eq_one_of_squarefree hsq hp, Nat.sub_self, pow_zero, mul_one]

private lemma gamma0PsiNew_eq_prod_of_squarefree {N : ℕ} (hsq : Squarefree N) :
    gamma0PsiNew N = ∏ p ∈ N.primeFactors, (p - 1) := by
  rw [gamma0PsiNew_def, ite_eq_right hsq.ne_zero]; refine Finset.prod_congr rfl fun p hp ↦ ?_
  dsimp only; rw [factorization_eq_one_of_squarefree hsq hp, ite_eq_left rfl]

private lemma primeFactors_prod_of_forall_prime {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := Nat.coprime_prod_right_iff.mpr fun q hq ↦
      hp.coprime_iff_not_dvd.mpr fun hdvd ↦
        hps (((Nat.prime_dvd_prime_iff_eq hp (hs' q hq)).mp hdvd) ▸ hq)
    rw [Finset.prod_insert hps, hcop.primeFactors_mul, hp.primeFactors, ih hs',
      Finset.singleton_union]

private lemma two_pow_le_prod_of_two_le (s : Finset ℕ) {f : ℕ → ℕ} (hf : ∀ q ∈ s, 2 ≤ f q) :
    2 ^ s.card ≤ ∏ q ∈ s, f q := by rw [← Finset.prod_const]; exact Finset.prod_le_prod hf

private lemma apply_le_two_mul_of_prod_le {s : Finset ℕ} {f : ℕ → ℕ} {C : ℕ}
    (hf : ∀ q ∈ s, 2 ≤ f q) (hprod : ∏ q ∈ s, f q ≤ C * 2 ^ s.card)
    {p : ℕ} (hp : p ∈ s) : f p ≤ 2 * C := by
  have hcard : s.card = (s.erase p).card + 1 := (Finset.card_erase_add_one hp).symm
  have herase := two_pow_le_prod_of_two_le (s.erase p) fun q hq ↦ hf q (Finset.mem_of_mem_erase hq)
  have hmul : f p * 2 ^ (s.erase p).card ≤ (2 * C) * 2 ^ (s.erase p).card :=
    calc f p * 2 ^ (s.erase p).card ≤ f p * ∏ q ∈ s.erase p, f q := Nat.mul_le_mul_left _ herase
      _ = ∏ q ∈ s, f q := Finset.mul_prod_erase s f hp
      _ ≤ C * 2 ^ s.card := hprod
      _ = (2 * C) * 2 ^ (s.erase p).card := by rw [hcard, pow_succ']; ring
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

private def primeSublists : List ℕ → List (List ℕ)
  | [] => [[]]
  | p :: ps => primeSublists ps ++ (primeSublists ps).map (p :: ·)

private lemma filter_mem_primeSublists (s : Finset ℕ) :
    ∀ ps : List ℕ, ps.filter (· ∈ s) ∈ primeSublists ps
  | [] => List.mem_singleton.mpr rfl
  | p :: ps => by
    rw [List.filter_cons, primeSublists, List.mem_append]; split_ifs
    · exact Or.inr (List.mem_map.mpr ⟨ps.filter (· ∈ s), filter_mem_primeSublists s ps, rfl⟩)
    · exact Or.inl (filter_mem_primeSublists s ps)

private lemma filter_toFinset_eq_of_subset {ps : List ℕ} {s : Finset ℕ}
    (hsub : ∀ p ∈ s, p ∈ ps) : (ps.filter (· ∈ s)).toFinset = s := by
  ext p; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h ↦ h.2, fun hp ↦ ⟨hsub p hp, hp⟩⟩

private lemma prod_primeFactors_pred_iff {N : ℕ} (hsq : Squarefree N) (f : ℕ → ℕ)
    (pred : ℕ → ℕ → Prop) [∀ a w, Decidable (pred a w)] (cands : List (List ℕ)) (target : Finset ℕ)
    (hcands : cands.all (fun ys ↦ decide ys.Nodup && ys.all (fun p ↦ decide p.Prime)) = true)
    (himg : ((cands.filter fun xs ↦ decide (pred (xs.map f).prod xs.length)).map
      List.prod).toFinset = target)
    (hmem : pred (∏ p ∈ N.primeFactors, f p) N.primeFactors.card →
      ∃ xs ∈ cands, xs.toFinset = N.primeFactors) :
    pred (∏ p ∈ N.primeFactors, f p) N.primeFactors.card ↔ N ∈ target := by
  have hcands' : ∀ xs ∈ cands, xs.Nodup ∧ ∀ p ∈ xs.toFinset, p.Prime := fun xs hxs ↦ by
    have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcands xs hxs)
    exact ⟨of_decide_eq_true h.1, fun p hp ↦
      of_decide_eq_true (List.all_eq_true.mp h.2 p (List.mem_toFinset.mp hp))⟩
  rw [← himg, List.mem_toFinset, List.mem_map]; refine ⟨fun hp ↦ ?_, ?_⟩
  · obtain ⟨xs, hxs_mem, hto⟩ := hmem hp
    have hnd := (hcands' xs hxs_mem).1
    have hpf : (∏ x ∈ xs.toFinset, f x) = (xs.map f).prod := List.prod_toFinset f hnd
    have hpid : (∏ x ∈ xs.toFinset, x) = xs.prod := by
      simpa using List.prod_toFinset (fun x ↦ x) hnd
    have hcard : xs.toFinset.card = xs.length := congrArg Finset.card (List.toFinset_eq hnd).symm
    rw [hto] at hpf hpid hcard
    exact ⟨xs, List.mem_filter.mpr ⟨hxs_mem, decide_eq_true (by rwa [← hpf, ← hcard])⟩,
      hpid.symm.trans (Nat.prod_primeFactors_of_squarefree hsq)⟩
  · rintro ⟨xs, hxs, rfl⟩
    obtain ⟨hxs_mem, hxs_p⟩ := List.mem_filter.mp hxs
    obtain ⟨hnd, hprime⟩ := hcands' xs hxs_mem
    have hpid : (∏ x ∈ xs.toFinset, x) = xs.prod := by
      simpa using List.prod_toFinset (fun x ↦ x) hnd
    rw [← hpid, primeFactors_prod_of_forall_prime hprime, List.prod_toFinset f hnd,
      congrArg Finset.card (List.toFinset_eq hnd).symm]
    exact of_decide_eq_true hxs_p

private lemma mem_prime_list_of_Icc (a b : ℕ) {p : ℕ} {ps : List ℕ} (hp : p.Prime) (ha : a ≤ p)
    (hb : p ≤ b) (hsub : ∀ q ∈ Finset.Icc a b, ¬ q.Prime ∨ q ∈ ps) : p ∈ ps :=
  (hsub p (Finset.mem_Icc.mpr ⟨ha, hb⟩)).resolve_left (not_not.mpr hp)

private lemma exists_sublist_primes_up_to_eleven {N : ℕ}
    (hle : ∏ p ∈ N.primeFactors, (p + 1) ≤ 6 * 2 ^ N.primeFactors.card) :
    ∃ xs ∈ primeSublists [2, 3, 5, 7, 11], xs.toFinset = N.primeFactors :=
  ⟨([2, 3, 5, 7, 11] : List ℕ).filter (· ∈ N.primeFactors),
    filter_mem_primeSublists N.primeFactors [2, 3, 5, 7, 11],
    filter_toFinset_eq_of_subset fun p hp ↦ by
      have hp_p := Nat.prime_of_mem_primeFactors hp
      have hple := apply_le_two_mul_of_prod_le
        (fun q hq ↦ by have := (Nat.prime_of_mem_primeFactors hq).two_le; omega) hle hp
      exact mem_prime_list_of_Icc 2 11 hp_p hp_p.two_le (by omega) (by decide)⟩

private lemma mem_odd_primes_lt_seventeen {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 17) :
    p ∈ ([3, 5, 7, 11, 13] : List ℕ) :=
  mem_prime_list_of_Icc 3 16 hp (lt_of_le_of_ne hp.two_le hp2.symm) (by omega) (by decide)

/-- Squarefree levels with $\psi(N) \le 6 \cdot 2^{\omega(N)}$ are precisely
$N \in \{1, 2, 3, 5, 6, 7, 10, 11, 14, 15\}$. -/
theorem gamma0Psi_le_six_mul_two_pow_iff {N : ℕ} (hsq : Squarefree N) :
    gamma0Psi N ≤ 6 * 2 ^ N.primeFactors.card ↔
      N ∈ ({1, 2, 3, 5, 6, 7, 10, 11, 14, 15} : Finset ℕ) := by
  rw [gamma0Psi_eq_prod_of_squarefree hsq]
  exact prod_primeFactors_pred_iff hsq (· + 1) (fun a w ↦ a ≤ 6 * 2 ^ w)
    (primeSublists [2, 3, 5, 7, 11]) _ (by decide) (by decide) exists_sublist_primes_up_to_eleven

/-- Squarefree levels with $\psi(N) = 6 \cdot 2^{\omega(N)}$ are precisely
$N \in \{11, 14, 15\}$. -/
theorem gamma0Psi_eq_six_mul_two_pow_iff {N : ℕ} (hsq : Squarefree N) :
    gamma0Psi N = 6 * 2 ^ N.primeFactors.card ↔ N ∈ ({11, 14, 15} : Finset ℕ) := by
  rw [gamma0Psi_eq_prod_of_squarefree hsq]
  exact prod_primeFactors_pred_iff hsq (· + 1) (fun a w ↦ a = 6 * 2 ^ w)
    (primeSublists [2, 3, 5, 7, 11]) _ (by decide) (by decide) fun heq ↦
      exists_sublist_primes_up_to_eleven heq.le

private def newCandPrimeLists : List (List ℕ) :=
  let odd := primeSublists [3, 5, 7, 11, 13]
  odd ++ odd.map (2 :: ·) ++ [[2, 17], [2, 3, 17], [2, 19], [2, 3, 19], [2, 23], [2, 3, 23]]

/-- Squarefree levels with $\psi'(N) \le 6 \cdot 2^{\omega(N)}$ are precisely the 34 levels in
$\{1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 21, 22, 26, 30, 33, 34, 35, 38, 39, 42, 46, 66, 70, 78,
102, 105, 110, 114, 130, 138, 210, 330, 390\}$. -/
theorem gamma0PsiNew_le_six_mul_two_pow_iff {N : ℕ} (hsq : Squarefree N) :
    gamma0PsiNew N ≤ 6 * 2 ^ N.primeFactors.card ↔
      N ∈ ({1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 21, 22, 26, 30, 33, 34, 35, 38, 39, 42, 46,
            66, 70, 78, 102, 105, 110, 114, 130, 138, 210, 330, 390} : Finset ℕ) := by
  rw [gamma0PsiNew_eq_prod_of_squarefree hsq]
  refine prod_primeFactors_pred_iff hsq (· - 1) (fun a w ↦ a ≤ 6 * 2 ^ w)
    newCandPrimeLists _ (by decide) (by decide) fun hle ↦ ?_
  have hodd_two_le : ∀ q ∈ N.primeFactors, q ≠ 2 → 2 ≤ q - 1 := fun q hq hq2 ↦ by
    have := lt_of_le_of_ne (Nat.prime_of_mem_primeFactors hq).two_le hq2.symm; omega
  by_cases h2 : 2 ∈ N.primeFactors
  · let t := N.primeFactors.erase 2
    have hs_eq : insert 2 t = N.primeFactors := Finset.insert_erase h2
    have hcard : N.primeFactors.card = t.card + 1 := (Finset.card_erase_add_one h2).symm
    have ht_le : ∏ p ∈ t, (p - 1) ≤ 12 * 2 ^ t.card := by
      have hmul := Finset.mul_prod_erase N.primeFactors (fun p ↦ p - 1) h2
      rw [show 2 - 1 = 1 from rfl, one_mul] at hmul; rw [hmul]
      exact hle.trans (by rw [hcard, pow_succ']; ring_nf; rfl)
    have ht_two : ∀ q ∈ t, 2 ≤ q - 1 := fun q hq ↦
      hodd_two_le q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
    by_cases hbig : ∃ p₀ ∈ t, 17 ≤ p₀
    · obtain ⟨p₀, hp₀t, hp₀17⟩ := hbig
      have hp₀_p : p₀.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp₀t)
      have hp₀25 := apply_le_two_mul_of_prod_le ht_two ht_le hp₀t
      have hp₀_mem : p₀ ∈ ([17, 19, 23] : List ℕ) :=
        mem_prime_list_of_Icc 17 25 hp₀_p hp₀17 (by omega) (by decide)
      let u := t.erase p₀
      have ht_card : t.card = u.card + 1 := (Finset.card_erase_add_one hp₀t).symm
      have hu_sub : u ⊆ {3} := fun q hq ↦ by
        have hqt : q ∈ t := Finset.mem_of_mem_erase hq
        have hq_p : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hqt)
        have hq3 : 3 ≤ q := lt_of_le_of_ne hq_p.two_le (Finset.ne_of_mem_erase hqt).symm
        have hu_card : u.card = (u.erase q).card + 1 := (Finset.card_erase_add_one hq).symm
        have hrem := two_pow_le_prod_of_two_le (u.erase q) fun r hr ↦
          ht_two r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))
        have hu_prod := (Nat.mul_le_mul_left (q - 1) hrem).trans
          (Finset.mul_prod_erase u (fun r ↦ r - 1) hq).le
        have h16 : (16 * (q - 1)) * 2 ^ (u.erase q).card ≤ 48 * 2 ^ (u.erase q).card := by
          rw [mul_assoc]; calc 16 * ((q - 1) * 2 ^ (u.erase q).card)
              ≤ (p₀ - 1) * ∏ r ∈ u, (r - 1) := Nat.mul_le_mul (by omega) hu_prod
            _ = ∏ r ∈ t, (r - 1) := Finset.mul_prod_erase t (fun r ↦ r - 1) hp₀t
            _ ≤ 12 * 2 ^ t.card := ht_le
            _ = 48 * 2 ^ (u.erase q).card := by rw [ht_card, hu_card, pow_succ', pow_succ']; ring
        have hq_le : 16 * (q - 1) ≤ 48 := Nat.le_of_mul_le_mul_right h16 (by positivity)
        rcases (show q = 3 ∨ q = 4 by omega) with rfl | rfl
        · exact Finset.mem_singleton_self 3
        · exact absurd hq_p (by decide)
      have ht_eq : insert p₀ u = t := Finset.insert_erase hp₀t
      rcases Finset.subset_singleton_iff.mp hu_sub with hu0 | hu3
      · refine ⟨[2, p₀], by fin_cases hp₀_mem <;> decide, ?_⟩
        rw [← hs_eq, ← ht_eq, hu0]; ext; simp
      · refine ⟨[2, 3, p₀], by fin_cases hp₀_mem <;> decide, ?_⟩
        rw [← hs_eq, ← ht_eq, hu3]; ext; simp; tauto
    · push Not at hbig
      let ys := ([3, 5, 7, 11, 13] : List ℕ).filter (· ∈ t)
      have hys_sub : ∀ p ∈ t, p ∈ ([3, 5, 7, 11, 13] : List ℕ) := fun p hp ↦
        mem_odd_primes_lt_seventeen (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
          (Finset.ne_of_mem_erase hp) (hbig p hp)
      refine ⟨2 :: ys, List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨ys, filter_mem_primeSublists t [3, 5, 7, 11, 13], rfl⟩)), ?_⟩
      rw [List.toFinset_cons, filter_toFinset_eq_of_subset hys_sub, hs_eq]
  · have hs_two : ∀ q ∈ N.primeFactors, 2 ≤ q - 1 := fun q hq ↦
      hodd_two_le q hq (ne_of_mem_of_not_mem hq h2)
    refine ⟨([3, 5, 7, 11, 13] : List ℕ).filter (· ∈ N.primeFactors),
      List.mem_append_left _ (List.mem_append_left _
        (filter_mem_primeSublists N.primeFactors [3, 5, 7, 11, 13])),
      filter_toFinset_eq_of_subset fun p hp ↦ mem_odd_primes_lt_seventeen
        (Nat.prime_of_mem_primeFactors hp) (ne_of_mem_of_not_mem hp h2)
        (by have := apply_le_two_mul_of_prod_le hs_two hle hp; omega)⟩

end LevelReductions

/-! ### 3. Precomputed trace-table covering criterion and classification -/

section SignPatternClassification

private def signLists : ℕ → List (List ℤ)
  | 0 => [[]]
  | t + 1 => (signLists t).map (1 :: ·) ++ (signLists t).map (-1 :: ·)

private lemma mem_signLists_iff : ∀ {t : ℕ} {l : List ℤ},
    l ∈ signLists t ↔ l.length = t ∧ ∀ x ∈ l, x = 1 ∨ x = -1
  | 0, l => by
    simp only [signLists, List.mem_singleton]
    exact ⟨by rintro rfl; simp, fun ⟨hlen, _⟩ ↦ List.eq_nil_of_length_eq_zero hlen⟩
  | t + 1, l => by
    simp only [signLists, List.mem_append, List.mem_map]; refine ⟨?_, ?_⟩
    · rintro (⟨xs, hxs, rfl⟩ | ⟨xs, hxs, rfl⟩) <;> obtain ⟨hlen, hmem⟩ := mem_signLists_iff.mp hxs
      · exact ⟨by simp [hlen], fun x hx ↦ (List.mem_cons.mp hx).elim Or.inl (hmem x)⟩
      · exact ⟨by simp [hlen], fun x hx ↦ (List.mem_cons.mp hx).elim Or.inr (hmem x)⟩
    · rcases l with _ | ⟨x, xs⟩; · simp
      rintro ⟨hlen, hmem⟩; rw [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hxs := mem_signLists_iff.mpr ⟨hlen, fun y hy ↦ hmem y (List.mem_cons_of_mem x hy)⟩
      rcases hmem x List.mem_cons_self with rfl | rfl
      · exact Or.inl ⟨xs, hxs, rfl⟩
      · exact Or.inr ⟨xs, hxs, rfl⟩

private lemma prod_sortedFinsetList_int {N : ℕ} {s : Finset ℕ} (hle : ∀ p ∈ s, p ≤ N)
    (f : ℕ → ℤ) : ((sortedFinsetList N s).map f).prod = ∏ p ∈ s, f p := by
  rw [← List.prod_toFinset f (sortedFinsetList_nodup N s), sortedFinsetList_toFinset hle]

private lemma sum_sortedFinsetList_rat {N : ℕ} {s : Finset ℕ} (hle : ∀ d ∈ s, d ≤ N)
    (f : ℕ → ℚ) : ((sortedFinsetList N s).map f).sum = ∑ d ∈ s, f d := by
  rw [← List.sum_toFinset f (sortedFinsetList_nodup N s), sortedFinsetList_toFinset hle]

private def evalSignListVals (invTwoPow : ℚ) (ps : List ℕ) (divPrimes : List (List ℕ))
    (bases25 : List ℚ) (trs25 : List (List ℚ)) (l : List ℤ) : List ℕ :=
  let signVec : List ℚ := divPrimes.map fun dps ↦ ((dps.map (lookupPrimeSign ps l)).prod : ℚ)
  List.zipWith (fun b tv ↦ (invTwoPow * (b + (List.zipWith (· * ·) signVec tv).sum)).num.toNat)
    bases25 trs25

private def passingSignLists (N a : ℕ) (base : ℕ → ℚ) (tr : ℕ → ℕ → ℚ) : List (List ℤ) :=
  let ps := sortedFinsetList N N.primeFactors
  let divs := sortedFinsetList N (N.divisors.erase 1)
  let divPrimes := divs.map fun d ↦ sortedFinsetList d d.primeFactors
  let bases25 := (List.range' 1 25).map base
  let trs12 := (List.range' 2 12).map fun k ↦ divs.map fun d ↦ tr d k
  let trs25 := (divs.map (fun d ↦ tr d 1) :: trs12) ++ trs12
  let invTwoPow := ((2 : ℚ) ^ ps.length)⁻¹; let window := List.range (2 * a)
  (signLists ps.length).filter fun l ↦
    let vals := evalSignListVals invTwoPow ps divPrimes bases25 trs25 l
    window.all fun n ↦ vals.any (· == n)

private lemma mem_passingSignLists_iff {N a : ℕ} {base : ℕ → ℚ} {tr : ℕ → ℕ → ℚ}
    (htr_per : ∀ d ∈ N.divisors.erase 1, ∀ k ≥ 2, tr d (k + 12) = tr d k)
    {l : List ℤ} (hl : l ∈ signLists N.primeFactors.card) :
    l ∈ passingSignLists N a base tr ↔ ((List.range (2 * a)).all fun n ↦ (List.range' 1 25).any
      fun k ↦ (((2 : ℚ) ^ N.primeFactors.card)⁻¹ *
        (base k + ∑ d ∈ N.divisors.erase 1, (signOfPrimeSignList N l d : ℚ) * tr d k)).num.toNat
          == n) = true := by
  have hω : (sortedFinsetList N N.primeFactors).length = N.primeFactors.card := by
    rw [sortedFinsetList_eq_sort fun _ hp ↦ Nat.le_of_mem_primeFactors hp, Finset.length_sort]
  have hdivs_le : ∀ d ∈ N.divisors.erase 1, d ≤ N := fun d hd ↦
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hd)).2)
      (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd))
  let divs := sortedFinsetList N (N.divisors.erase 1)
  have htrs_shift : (List.range' 2 12).map (fun k ↦ divs.map fun d ↦ tr d k) =
      ((List.range' 2 12).map (· + 12)).map (fun k ↦ divs.map fun d ↦ tr d k) := by
    rw [List.map_map]; refine List.map_congr_left fun k hk ↦ List.map_congr_left fun d hd ↦
      (htr_per d (of_decide_eq_true (List.mem_filter.mp hd).2) k (List.mem_range'_1.mp hk).1).symm
  have htrs25 : (divs.map (fun d ↦ tr d 1) ::
        (List.range' 2 12).map (fun k ↦ divs.map fun d ↦ tr d k)) ++
        (List.range' 2 12).map (fun k ↦ divs.map fun d ↦ tr d k) =
      (List.range' 1 25).map (fun k ↦ divs.map fun d ↦ tr d k) := by
    conv_lhs => rhs; rw [htrs_shift]
    rw [show List.range' 1 25 = (1 :: List.range' 2 12) ++ (List.range' 2 12).map (· + 12)
      by decide, List.map_append, List.map_cons]
  have hsignVec : (divs.map fun d ↦ sortedFinsetList d d.primeFactors).map
      (fun dps ↦ ((dps.map (lookupPrimeSign (sortedFinsetList N N.primeFactors) l)).prod : ℚ)) =
      divs.map (fun d ↦ (signOfPrimeSignList N l d : ℚ)) := by
    rw [List.map_map]; refine List.map_congr_left fun d _ ↦ ?_
    rw [Function.comp_apply,
      prod_sortedFinsetList_int (fun _ hp ↦ Nat.le_of_mem_primeFactors hp), signOfPrimeSignList_def]
  dsimp only [passingSignLists, evalSignListVals]
  rw [List.mem_filter, hω, hsignVec, htrs25, List.zipWith_map, List.zipWith_self]
  have hmap : List.map (fun x ↦ (((2 : ℚ) ^ N.primeFactors.card)⁻¹ * (base x +
      (List.zipWith (· * ·) (divs.map fun d ↦ (signOfPrimeSignList N l d : ℚ))
        (divs.map fun d ↦ tr d x)).sum)).num.toNat) (List.range' 1 25) =
      (List.range' 1 25).map fun k ↦ (((2 : ℚ) ^ N.primeFactors.card)⁻¹ * (base k +
        ∑ d ∈ N.divisors.erase 1, (signOfPrimeSignList N l d : ℚ) * tr d k)).num.toNat :=
    List.map_congr_left fun _ _ ↦ by
      rw [List.zipWith_map, List.zipWith_self, sum_sortedFinsetList_rat hdivs_le]
  rw [hmap]; simp_rw [List.any_map]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hl, h⟩⟩

private def fullPassingSignLists (N : ℕ) : List (List ℤ) :=
  passingSignLists N (2 * gamma0Psi N / 2 ^ N.primeFactors.card)
    (shimuraCuspDimRat N) (fastAtkinLehnerCuspTraceRat N)

private def newPassingSignLists (N : ℕ) : List (List ℤ) :=
  passingSignLists N (2 * gamma0PsiNew N / 2 ^ N.primeFactors.card)
    (martinNewCuspDimRat N) (fastAtkinLehnerNewTraceRat N)

private lemma forall_exists_finrank_cuspFormsSignPattern_iff_mem_fullPassingSignLists
    {N : ℕ} (hsq : Squarefree N) (σ : AtkinLehnerSignPattern N) :
    (∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) = n) ↔
      primeSignList σ ∈ fullPassingSignLists N := by
  have hl := mem_signLists_iff.mpr ⟨length_primeSignList σ, fun _ hx ↦ mem_primeSignList σ hx⟩
  rw [forall_exists_finrank_cuspFormsSignPattern_iff_all_any hsq σ, fullPassingSignLists,
    mem_passingSignLists_iff (fun _ _ _ hk ↦ fastAtkinLehnerCuspTraceRat_add_twelve hk) hl]
  simp_rw [fastSignPatternDimNat_eq_of_primeSignList hsq σ, fastSignPatternDimNat_def,
    fastSignPatternDimRat_def]

private lemma forall_exists_finrank_cuspFormsNewSignPattern_iff_mem_newPassingSignLists
    {N : ℕ} (hsq : Squarefree N) (σ : AtkinLehnerSignPattern N) :
    (∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧
      Module.finrank ℂ (cuspFormsNewSignPattern hsq σ (2 * (k : ℤ))) = n) ↔
      primeSignList σ ∈ newPassingSignLists N := by
  have hl := mem_signLists_iff.mpr ⟨length_primeSignList σ, fun _ hx ↦ mem_primeSignList σ hx⟩
  rw [forall_exists_finrank_cuspFormsNewSignPattern_iff_all_any hsq σ, newPassingSignLists,
    mem_passingSignLists_iff
      (fun _ hd _ hk ↦ fastAtkinLehnerNewTraceRat_add_twelve (Finset.ne_of_mem_erase hd) hk) hl]
  simp_rw [fastNewSignPatternDimNat_eq_of_primeSignList hsq σ, fastNewSignPatternDimNat_def,
    fastNewSignPatternDimRat_def]

private lemma denom_le_of_hasMultisetDensity {α : ℕ → ℕ} {m w : ℕ} (hm : 1 ≤ m)
    (hd : HasMultisetDensity α ((6 * (2 : ℝ) ^ w) / (m : ℝ)))
    (hsurj : ∀ n : ℕ, ∃ k ≥ 1, α k = n) : m ≤ 6 * 2 ^ w := by
  have hpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  exact_mod_cast (one_le_div hpos).mp (hd.one_le_of_forall_exists hsurj)

private lemma fullPassingSignLists_check :
    ([1, 2, 3, 5, 6, 7, 10, 11, 14, 15] : List ℕ).all (fun N ↦ fullPassingSignLists N ==
      (signLists N.primeFactors.card).filter fun l ↦ !(N == 10 && l == [1, -1])) = true := by
  decide +kernel

/-- Complete classification of surjective full sign-pattern dimension sequences: for squarefree
level $N$ and sign pattern $\sigma$, $\{\dim_{\mathbb{C}} S_{2k}^\sigma(\Gamma_0(N))\}_{k \ge 1}$
attains every natural number iff $N \in \{1, 2, 3, 5, 6, 7, 10, 11, 14, 15\}$ and
$(N, \mathrm{primeSignList}(\sigma)) \neq (10, [1, -1])$. -/
theorem forall_exists_finrank_cuspFormsSignPattern_iff {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) :
    (∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) = n) ↔
      N ∈ ({1, 2, 3, 5, 6, 7, 10, 11, 14, 15} : Finset ℕ) ∧
        ¬ (N = 10 ∧ primeSignList σ = [1, -1]) := by
  have hl := mem_signLists_iff.mpr ⟨length_primeSignList σ, fun _ hx ↦ mem_primeSignList σ hx⟩
  have hmem_iff : ∀ hN : N ∈ ({1, 2, 3, 5, 6, 7, 10, 11, 14, 15} : Finset ℕ),
      primeSignList σ ∈ fullPassingSignLists N ↔ ¬ (N = 10 ∧ primeSignList σ = [1, -1]) := by
    intro hN
    have hN_list : N ∈ ([1, 2, 3, 5, 6, 7, 10, 11, 14, 15] : List ℕ) := by fin_cases hN <;> decide
    have heq := beq_iff_eq.mp (List.all_eq_true.mp fullPassingSignLists_check N hN_list)
    rw [heq, List.mem_filter, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
      beq_eq_false_iff_ne]
    exact ⟨fun ⟨_, h⟩ ⟨h1, h2⟩ ↦ h.elim (fun hn ↦ hn h1) (fun hl' ↦ hl' h2),
      fun h ↦ ⟨hl, Classical.not_and_iff_not_or_not.mp h⟩⟩
  refine ⟨fun hsurj ↦ ?_, fun ⟨hN, hne⟩ ↦
    (forall_exists_finrank_cuspFormsSignPattern_iff_mem_fullPassingSignLists hsq σ).mpr
      ((hmem_iff hN).mpr hne)⟩
  have hN := (gamma0Psi_le_six_mul_two_pow_iff hsq).mp
    (denom_le_of_hasMultisetDensity (gamma0Psi_pos (Nat.one_le_iff_ne_zero.mpr hsq.ne_zero))
      (hasMultisetDensity_finrank_cuspFormsSignPattern hsq σ) hsurj)
  exact ⟨hN, (hmem_iff hN).mp
    ((forall_exists_finrank_cuspFormsSignPattern_iff_mem_fullPassingSignLists hsq σ).mp hsurj)⟩

private def newFullSuccessLevels : Finset ℕ :=
  {1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 26, 30, 42, 66, 70, 78, 210}

private def newCandLevels : Finset ℕ :=
  {1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 21, 22, 26, 30, 33, 34, 35, 38, 39, 42, 46,
   66, 70, 78, 102, 105, 110, 114, 130, 138, 210, 330, 390}

private def expectedNewSignLists (N : ℕ) : List (List ℤ) :=
  (signLists N.primeFactors.card).filter fun l ↦
    decide (N ∈ newFullSuccessLevels ∨ (N, l) ∈ sporadicNewSignPatterns)

private lemma newPassingSignLists_check_part1 :
    ([1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 21, 22, 26, 30, 33, 34, 35, 38, 39] : List ℕ).all
      (fun N ↦ newPassingSignLists N == expectedNewSignLists N) = true := by decide +kernel

private lemma newPassingSignLists_check_part2 :
    ([42, 46, 66, 70, 78, 102, 105, 110, 114, 130, 138, 210, 330, 390] : List ℕ).all
      (fun N ↦ newPassingSignLists N == expectedNewSignLists N) = true := by decide +kernel

private lemma newPassingSignLists_iff_of_cand {N : ℕ} (hN : N ∈ newCandLevels)
    {l : List ℤ} (hl : l ∈ signLists N.primeFactors.card) :
    l ∈ newPassingSignLists N ↔ N ∈ newFullSuccessLevels ∨ (N, l) ∈ sporadicNewSignPatterns := by
  have hsplit :
      N ∈ ([1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 21, 22, 26, 30, 33, 34, 35, 38, 39] : List ℕ) ∨
      N ∈ ([42, 46, 66, 70, 78, 102, 105, 110, 114, 130, 138, 210, 330, 390] : List ℕ) := by
    fin_cases hN <;> decide
  have heq : newPassingSignLists N = expectedNewSignLists N :=
    hsplit.elim (fun h1 ↦ beq_iff_eq.mp (List.all_eq_true.mp newPassingSignLists_check_part1 N h1))
      (fun h2 ↦ beq_iff_eq.mp (List.all_eq_true.mp newPassingSignLists_check_part2 N h2))
  rw [heq, expectedNewSignLists, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hl, h⟩⟩

/-- Complete classification of surjective newspace sign-pattern dimension sequences: for squarefree
level $N$ and sign pattern $\sigma$,
$\{\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}, \sigma}(\Gamma_0(N))\}_{k \ge 1}$ attains every natural
number iff $N \in \{1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 26, 30, 42, 66, 70, 78, 210\}$ or
$(N, \mathrm{primeSignList}(\sigma)) \in \mathrm{sporadicNewSignPatterns}$. -/
theorem forall_exists_finrank_cuspFormsNewSignPattern_iff {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) :
    (∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧
      Module.finrank ℂ (cuspFormsNewSignPattern hsq σ (2 * (k : ℤ))) = n) ↔
      N ∈ ({1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 26, 30, 42, 66, 70, 78, 210} : Finset ℕ) ∨
        (N, primeSignList σ) ∈ sporadicNewSignPatterns := by
  have hl := mem_signLists_iff.mpr ⟨length_primeSignList σ, fun _ hx ↦ mem_primeSignList σ hx⟩
  change _ ↔ N ∈ newFullSuccessLevels ∨ (N, primeSignList σ) ∈ sporadicNewSignPatterns
  refine ⟨fun hsurj ↦ ?_, fun htarget ↦ ?_⟩
  · have hN : N ∈ newCandLevels := (gamma0PsiNew_le_six_mul_two_pow_iff hsq).mp
      (denom_le_of_hasMultisetDensity (gamma0PsiNew_pos (Nat.one_le_iff_ne_zero.mpr hsq.ne_zero))
        (hasMultisetDensity_finrank_cuspFormsNewSignPattern hsq σ) hsurj)
    exact (newPassingSignLists_iff_of_cand hN hl).mp
      ((forall_exists_finrank_cuspFormsNewSignPattern_iff_mem_newPassingSignLists hsq σ).mp hsurj)
  · have hN : N ∈ newCandLevels := htarget.elim (by intro h; fin_cases h <;> decide) fun hspor ↦
      (by decide +kernel : sporadicNewSignPatterns.image Prod.fst ⊆ newCandLevels)
        (Finset.mem_image_of_mem Prod.fst hspor)
    exact (forall_exists_finrank_cuspFormsNewSignPattern_iff_mem_newPassingSignLists hsq σ).mpr
      ((newPassingSignLists_iff_of_cand hN hl).mpr htarget)

/-- Joint classification of weight-indexed sign-pattern dimension sequences for
$S_{2k}^\sigma(\Gamma_0(N))$ and $S_{2k}^{\mathrm{new}, \sigma}(\Gamma_0(N))$ ($N$ squarefree). -/
theorem forall_exists_finrank_cuspFormsSignPattern_and_new_iff {N : ℕ} (hsq : Squarefree N)
    (σ : AtkinLehnerSignPattern N) :
    ((∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ Module.finrank ℂ (cuspFormsSignPattern hsq σ (2 * (k : ℤ))) = n) ↔
      N ∈ ({1, 2, 3, 5, 6, 7, 10, 11, 14, 15} : Finset ℕ) ∧
        ¬ (N = 10 ∧ primeSignList σ = [1, -1])) ∧
    ((∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧
        Module.finrank ℂ (cuspFormsNewSignPattern hsq σ (2 * (k : ℤ))) = n) ↔
      N ∈ ({1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 26, 30, 42, 66, 70, 78, 210} : Finset ℕ) ∨
        (N, primeSignList σ) ∈ sporadicNewSignPatterns) :=
  ⟨forall_exists_finrank_cuspFormsSignPattern_iff hsq σ,
    forall_exists_finrank_cuspFormsNewSignPattern_iff hsq σ⟩
end SignPatternClassification
end Papers.arxiv_2507_12340
