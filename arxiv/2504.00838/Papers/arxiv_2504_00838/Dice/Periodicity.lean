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
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Torsion

import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Factors
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Main Periodicity Theorem and Infiniteness of Dice Groups

This module formalizes the main periodicity theorem for dice groups acting on spherically
homogeneous rooted trees, together with general finite generation and infiniteness of dice groups,
under standard Lean axioms. Levels are 0-indexed (`i : ℕ` corresponds to $i + 1$ in the source
paper).

## Main declarations

* `Papers.arxiv_2504_00838.IsPrimeSetProduct`: positive integers whose prime divisors lie in `P`.
* `Papers.arxiv_2504_00838.DiceRoll.wLength`,
  `Papers.arxiv_2504_00838.DiceRoll.faceDiceSubgroup`: reduced syllable $w$-length and face
  subgroups.
* `Papers.arxiv_2504_00838.diceGroupAt_fg`, `Papers.arxiv_2504_00838.diceGroup_fg`,
  `Papers.arxiv_2504_00838.diceGroupAt_infinite`, `Papers.arxiv_2504_00838.diceGroup_infinite`:
  every dice group $G_i$ (and $G = G_0$) is finitely generated and infinite.
* `Papers.arxiv_2504_00838.diceGroupAt_periodic`, `Papers.arxiv_2504_00838.diceGroup_periodic`:
  periodicity and `P`-prime-product orders under infinitely many lucky steps (**D**–**DDmin**).

## Source correspondence

Formalizes Subsection 3.4 and Theorem `\label{Tmain}` of
`dice-3.tex` (`arXiv:2504.00838`, lines 589–707) under standard Lean
axioms.

## Formalization Notes

In the source proof's reduced presentation display (`dice-3.tex`, line 618), syllable exponents on
$v_\gamma^n$ are governed by $\mathrm{ord}(w_i) \mid q$ rather than $p_i$ when $P$ contains
distinct primes, and on line 661 shifting an $h$-coset $\alpha\langle h\rangle$ to
$\langle h\rangle$ uses $g^{\alpha^{-1}}$; formalizing syllables over `ℤ` with $v_\gamma^n \ne 1$
and conjugating by $\alpha^{-1}$ makes every step of the source proof exact without affecting the
theorem statement. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_00838

open TreeAut

/-! ### Products of Primes from a Finite Set -/

/-- A positive integer `n` is a product of primes from `P` (is `P`-smooth) if `0 < n` and every
prime divisor of `n` belongs to `P`. -/
def IsPrimeSetProduct (P : Finset ℕ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ r : ℕ, r.Prime → r ∣ n → r ∈ P

theorem isPrimeSetProduct_def (P : Finset ℕ) (n : ℕ) :
    IsPrimeSetProduct P n = (0 < n ∧ ∀ r : ℕ, r.Prime → r ∣ n → r ∈ P) := by rfl

@[simp] theorem isPrimeSetProduct_iff (P : Finset ℕ) (n : ℕ) :
    IsPrimeSetProduct P n ↔ 0 < n ∧ ∀ r : ℕ, r.Prime → r ∣ n → r ∈ P := by rfl

theorem IsPrimeSetProduct.pos {P : Finset ℕ} {n : ℕ} (h : IsPrimeSetProduct P n) : 0 < n := h.1

theorem isPrimeSetProduct_one (P : Finset ℕ) : IsPrimeSetProduct P 1 :=
  ⟨Nat.one_pos, fun _ hr hdvd ↦ absurd (Nat.dvd_one.mp hdvd) hr.ne_one⟩

theorem isPrimeSetProduct_prime_of_mem {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (hmem : p ∈ P) :
    IsPrimeSetProduct P p :=
  ⟨hp.pos, fun _ hr hdvd ↦ (hp.dvd_iff_eq hr.ne_one).mp hdvd ▸ hmem⟩

theorem IsPrimeSetProduct.mul {P : Finset ℕ} {m n : ℕ}
    (hm : IsPrimeSetProduct P m) (hn : IsPrimeSetProduct P n) : IsPrimeSetProduct P (m * n) :=
  ⟨Nat.mul_pos hm.1 hn.1, fun r hr hdvd ↦ (hr.dvd_mul.mp hdvd).elim (hm.2 r hr) (hn.2 r hr)⟩

theorem IsPrimeSetProduct.pow {P : Finset ℕ} {n : ℕ} (hn : IsPrimeSetProduct P n) :
    ∀ k : ℕ, IsPrimeSetProduct P (n ^ k)
  | 0 => by simpa using isPrimeSetProduct_one P
  | k + 1 => by simpa [pow_succ] using (hn.pow k).mul hn

theorem isPrimeSetProduct_prod {ι : Type*} (s : Finset ι) {f : ι → ℕ} {P : Finset ℕ}
    (hf : ∀ x ∈ s, IsPrimeSetProduct P (f x)) : IsPrimeSetProduct P (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPrimeSetProduct_one P
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

theorem isPrimeSetProduct_of_dvd {P : Finset ℕ} {m n : ℕ} (hm : 0 < m) (hdvd : m ∣ n)
    (hn : IsPrimeSetProduct P n) : IsPrimeSetProduct P m :=
  ⟨hm, fun r hr hrdvd ↦ hn.2 r hr (hrdvd.trans hdvd)⟩

theorem isPrimeSetProduct_prod_primes {P : Finset ℕ} (hP : ∀ r ∈ P, r.Prime) :
    IsPrimeSetProduct P (∏ r ∈ P, r) :=
  isPrimeSetProduct_prod P fun _ hr ↦ isPrimeSetProduct_prime_of_mem (hP _ hr) hr

theorem isPrimeSetProduct_iff_exists_multiset {P : Finset ℕ} (hP : ∀ r ∈ P, r.Prime) (n : ℕ) :
    IsPrimeSetProduct P n ↔ ∃ M : Multiset ℕ, (∀ r ∈ M, r ∈ P) ∧ M.prod = n := by
  refine ⟨fun hn ↦ ⟨(Nat.primeFactorsList n : Multiset ℕ), fun r hr ↦ ?_, ?_⟩, ?_⟩
  · rw [Multiset.mem_coe, Nat.mem_primeFactorsList hn.1.ne'] at hr; exact hn.2 r hr.1 hr.2
  · rw [Multiset.prod_coe, Nat.prod_primeFactorsList hn.1.ne']
  · rintro ⟨M, hM, rfl⟩
    induction M using Multiset.induction_on with
    | empty => simpa using isPrimeSetProduct_one P
    | @cons a M ih =>
        have ha : a ∈ P := hM a (Multiset.mem_cons_self a M)
        simpa [Multiset.prod_cons] using (isPrimeSetProduct_prime_of_mem (hP a ha) ha).mul
          (ih fun r hr ↦ hM r (Multiset.mem_cons_of_mem hr))

theorem isOfFinOrder_and_isPrimeSetProduct_orderOf_of_pow_eq_one {G : Type*} [Monoid G]
    {P : Finset ℕ} {g : G} {n : ℕ} (hn : IsPrimeSetProduct P n) (hg : g ^ n = 1) :
    IsOfFinOrder g ∧ IsPrimeSetProduct P (orderOf g) :=
  let hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn.1, hg⟩
  ⟨hfin, isPrimeSetProduct_of_dvd hfin.orderOf_pos (orderOf_dvd_of_pow_eq_one hg) hn⟩

/-! ### Reduced Syllable Presentations and `wLength` -/

namespace DiceRoll

variable (R : DiceRoll)

/-- Evaluation of a syllable list `l : List (R.alphabet i × ℤ)` as $\prod_{(\gamma, n) \in l}
v_\gamma^n$ in $\mathrm{Aut}\,T_{\langle i \rangle}$. -/
noncomputable def evalSyllables (i : ℕ) :
    List (R.alphabet i × ℤ) → SphericalTreeAut R.alphabet i
  | [] => 1
  | s :: l => R.wConj i s.1 ^ s.2 * evalSyllables i l

@[simp] theorem evalSyllables_nil (i : ℕ) : R.evalSyllables i [] = 1 := by rfl

@[simp] theorem evalSyllables_cons (i : ℕ) (s : R.alphabet i × ℤ) (l : List (R.alphabet i × ℤ)) :
    R.evalSyllables i (s :: l) = R.wConj i s.1 ^ s.2 * R.evalSyllables i l := by rfl

@[simp] theorem evalSyllables_append (i : ℕ) (l₁ l₂ : List (R.alphabet i × ℤ)) :
    R.evalSyllables i (l₁ ++ l₂) = R.evalSyllables i l₁ * R.evalSyllables i l₂ := by
  induction l₁ with
  | nil => simp
  | cons _ _ ih => simp [ih, mul_assoc]

@[simp] theorem firstLevelPerm_evalSyllables (i : ℕ) (l : List (R.alphabet i × ℤ)) :
    (R.evalSyllables i l).firstLevelPerm = 1 := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih]

theorem restrictLetter_evalSyllables_cons (i : ℕ) (s : R.alphabet i × ℤ)
    (l : List (R.alphabet i × ℤ)) (β : R.alphabet i) :
    (R.evalSyllables i (s :: l)).restrictLetter β =
      (R.directedAut i).restrictLetter (s.1 * β) ^ s.2 *
        (R.evalSyllables i l).restrictLetter β := by
  rw [evalSyllables_cons, SphericalTreeAut.restrictLetter_mul, firstLevelPerm_evalSyllables,
    Equiv.Perm.one_apply, restrictLetter_wConj_zpow]

theorem evalSyllables_conj_rootedHom (i : ℕ) (l : List (R.alphabet i × ℤ)) (h : R.alphabet i) :
    (R.rootedHom i h)⁻¹ * R.evalSyllables i l * R.rootedHom i h =
      R.evalSyllables i (l.map fun s ↦ (s.1 * h, s.2)) := by
  induction l with
  | nil => simp
  | cons s l ih =>
      have hconj : (R.rootedHom i h)⁻¹ * R.wConj i s.1 ^ s.2 * R.rootedHom i h =
          R.wConj i (s.1 * h) ^ s.2 := by
        rw [← R.wConj_conj_rootedHom i s.1 h]
        have h1 : (R.rootedHom i h)⁻¹ * R.wConj i s.1 * ((R.rootedHom i h)⁻¹)⁻¹ =
            (R.rootedHom i h)⁻¹ * R.wConj i s.1 * R.rootedHom i h := by simp
        rw [← h1, conj_zpow]; simp
      rw [evalSyllables_cons, List.map_cons, evalSyllables_cons, ← hconj, ← ih]; group

theorem evalSyllables_mul_rootedHom (i : ℕ) (l : List (R.alphabet i × ℤ)) (h : R.alphabet i) :
    R.evalSyllables i l * R.rootedHom i h =
      R.rootedHom i h * R.evalSyllables i (l.map fun s ↦ (s.1 * h, s.2)) := by
  rw [← R.evalSyllables_conj_rootedHom i l h]; group

theorem evalSyllables_mem_groupAt (i : ℕ) (l : List (R.alphabet i × ℤ)) :
    R.evalSyllables i l ∈ R.groupAt i := by
  induction l with
  | nil => simp
  | cons s _ ih => exact mul_mem (zpow_mem (R.wConj_mem_groupAt i s.1) s.2) ih

/-- Reduced form for a syllable list at level `i`: nontrivial syllables and distinct adjacent
$\gamma \in H_i$. -/
def IsReducedSyllables (i : ℕ) (l : List (R.alphabet i × ℤ)) : Prop :=
  (∀ s ∈ l, R.wConj i s.1 ^ s.2 ≠ 1) ∧ List.IsChain (fun s₁ s₂ ↦ s₁.1 ≠ s₂.1) l

theorem isReducedSyllables_def (i : ℕ) (l : List (R.alphabet i × ℤ)) :
    R.IsReducedSyllables i l =
      ((∀ s ∈ l, R.wConj i s.1 ^ s.2 ≠ 1) ∧ List.IsChain (fun s₁ s₂ ↦ s₁.1 ≠ s₂.1) l) := by rfl

@[simp] theorem isReducedSyllables_iff (i : ℕ) (l : List (R.alphabet i × ℤ)) :
    R.IsReducedSyllables i l ↔
      (∀ s ∈ l, R.wConj i s.1 ^ s.2 ≠ 1) ∧ List.IsChain (fun s₁ s₂ ↦ s₁.1 ≠ s₂.1) l := by rfl

theorem isReducedSyllables_nil (i : ℕ) : R.IsReducedSyllables i [] :=
  ⟨fun _ h ↦ absurd h List.not_mem_nil, .nil⟩

private noncomputable def consSyllable (i : ℕ) (s : R.alphabet i × ℤ)
    (l : List (R.alphabet i × ℤ)) : List (R.alphabet i × ℤ) := by
  classical
  exact if R.wConj i s.1 ^ s.2 = 1 then l
    else match l with
      | [] => [s]
      | t :: l' =>
          if s.1 = t.1 then
            if R.wConj i s.1 ^ (s.2 + t.2) = 1 then l' else (s.1, s.2 + t.2) :: l'
          else s :: t :: l'

private lemma evalSyllables_consSyllable (i : ℕ) (s : R.alphabet i × ℤ)
    (l : List (R.alphabet i × ℤ)) :
    R.evalSyllables i (R.consSyllable i s l) = R.wConj i s.1 ^ s.2 * R.evalSyllables i l := by
  classical
  unfold consSyllable; split_ifs with hs
  · rw [hs, one_mul]
  · cases l with
    | nil => simp
    | cons t l' =>
        dsimp only; split_ifs with hst hsum
        · rw [evalSyllables_cons, ← hst, ← mul_assoc, ← zpow_add, hsum, one_mul]
        · rw [evalSyllables_cons, evalSyllables_cons, ← hst, ← mul_assoc, ← zpow_add]
        · rw [evalSyllables_cons]

private lemma isReducedSyllables_consSyllable (i : ℕ) (s : R.alphabet i × ℤ)
    {l : List (R.alphabet i × ℤ)} (hl : R.IsReducedSyllables i l) :
    R.IsReducedSyllables i (R.consSyllable i s l) := by
  classical
  unfold consSyllable; split_ifs with hs
  · exact hl
  · cases l with
    | nil => exact ⟨fun x hx ↦ List.mem_singleton.mp hx ▸ hs, .singleton s⟩
    | cons t l' =>
        rcases hl with ⟨hne, hch⟩; dsimp only; split_ifs with hst hsum
        · refine ⟨fun x hx ↦ hne x (List.mem_cons_of_mem t hx), ?_⟩
          cases l' with | nil => exact .nil | cons _ _ => exact (List.isChain_cons_cons.mp hch).2
        · refine ⟨fun x hx ↦ ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            exacts [hsum, hne x (List.mem_cons_of_mem t hx')]
          · cases l' with
            | nil => exact .singleton _
            | cons _ _ =>
                rcases List.isChain_cons_cons.mp hch with ⟨htu, hch'⟩
                exact List.isChain_cons_cons.mpr ⟨hst ▸ htu, hch'⟩
        · refine ⟨fun x hx ↦ ?_, List.isChain_cons_cons.mpr ⟨hst, hch⟩⟩
          rcases List.mem_cons.mp hx with rfl | hx'; exacts [hs, hne x hx']

private lemma sub_length_consSyllable_le (i : ℕ) (s : R.alphabet i × ℤ)
    (l : List (R.alphabet i × ℤ)) : (R.consSyllable i s l).length ≤ l.length + 1 := by
  classical
  unfold consSyllable; split_ifs
  · omega
  · cases l with
    | nil => simp
    | cons _ _ => dsimp only; split_ifs <;> [ (simp; omega); simp; simp ]

private noncomputable def reduceSyllables (i : ℕ) :
    List (R.alphabet i × ℤ) → List (R.alphabet i × ℤ)
  | [] => []
  | s :: l => R.consSyllable i s (reduceSyllables i l)

private lemma evalSyllables_reduceSyllables (i : ℕ) (l : List (R.alphabet i × ℤ)) :
    R.evalSyllables i (R.reduceSyllables i l) = R.evalSyllables i l := by
  induction l with
  | nil => rfl
  | cons s l ih => rw [reduceSyllables, evalSyllables_consSyllable, ih, evalSyllables_cons]

private lemma isReducedSyllables_reduceSyllables (i : ℕ) (l : List (R.alphabet i × ℤ)) :
    R.IsReducedSyllables i (R.reduceSyllables i l) := by
  induction l with
  | nil => exact R.isReducedSyllables_nil i
  | cons s _ ih => exact R.isReducedSyllables_consSyllable i s ih

private lemma length_reduceSyllables_le (i : ℕ) (l : List (R.alphabet i × ℤ)) :
    (R.reduceSyllables i l).length ≤ l.length := by
  induction l with
  | nil => simp [reduceSyllables]
  | cons s _ ih => exact (R.sub_length_consSyllable_le i s _).trans (Nat.add_le_add_right ih 1)

private lemma exists_evalSyllables_inv (i : ℕ) (l : List (R.alphabet i × ℤ)) :
    ∃ l' : List (R.alphabet i × ℤ),
      (∀ s ∈ l', ∃ t ∈ l, s.1 = t.1) ∧ (R.evalSyllables i l)⁻¹ = R.evalSyllables i l' := by
  induction l with
  | nil => exact ⟨[], fun _ hs ↦ absurd hs List.not_mem_nil, by simp⟩
  | cons s l ih =>
      rcases ih with ⟨l', hl', heq⟩
      refine ⟨l' ++ [(s.1, -s.2)], fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_append.mp hx with hx₁ | hx₂
        · rcases hl' x hx₁ with ⟨t, ht, hxt⟩; exact ⟨t, List.mem_cons_of_mem s ht, hxt⟩
        · exact ⟨s, List.mem_cons_self, by rw [List.mem_singleton.mp hx₂]⟩
      · rw [evalSyllables_cons, mul_inv_rev, heq, evalSyllables_append, evalSyllables_cons,
          evalSyllables_nil, mul_one, zpow_neg]

/-- Every element $g \in G_i$ admits a reduced syllable presentation
$g = h \cdot v_{\gamma_1}^{n_1} \cdots v_{\gamma_m}^{n_m}$. -/
theorem exists_reduced_presentation (i : ℕ) {g : SphericalTreeAut R.alphabet i}
    (hg : g ∈ R.groupAt i) :
    ∃ (h : R.alphabet i) (l : List (R.alphabet i × ℤ)),
      R.IsReducedSyllables i l ∧ g = R.rootedHom i h * R.evalSyllables i l := by
  rw [R.groupAt_def i] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | hx_basis
      · refine ⟨1, [(1, 1)], ⟨fun s hs ↦ ?_, .singleton _⟩, by simp⟩
        rcases List.mem_singleton.mp hs with rfl; simpa using R.directedAut_ne_one i
      · rcases (R.mem_basisAutSet_iff i x).mp hx_basis with ⟨j, rfl⟩
        exact ⟨cubeBasis (R.p i) (R.N i) j, [], R.isReducedSyllables_nil i,
          by simp [basisAut_def]⟩
  | one => exact ⟨1, [], R.isReducedSyllables_nil i, by simp⟩
  | mul _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨h₁, l₁, _, rfl⟩; rcases ih₂ with ⟨h₂, l₂, _, rfl⟩
      let l' := l₁.map (fun s ↦ (s.1 * h₂, s.2)) ++ l₂
      refine ⟨h₁ * h₂, R.reduceSyllables i l', R.isReducedSyllables_reduceSyllables i l', ?_⟩
      rw [R.evalSyllables_reduceSyllables i l', map_mul, mul_assoc,
        ← mul_assoc (R.evalSyllables i l₁), R.evalSyllables_mul_rootedHom i l₁ h₂]
      simp [l', mul_assoc]
  | inv _ _ ih =>
      rcases ih with ⟨h, l, _, rfl⟩
      rcases R.exists_evalSyllables_inv i l with ⟨l_inv, _, hl_inv⟩
      let l' := l_inv.map fun s ↦ (s.1 * h⁻¹, s.2)
      refine ⟨h⁻¹, R.reduceSyllables i l', R.isReducedSyllables_reduceSyllables i l', ?_⟩
      rw [R.evalSyllables_reduceSyllables i l', mul_inv_rev, hl_inv, ← map_inv,
        R.evalSyllables_mul_rootedHom i l_inv h⁻¹]

/-- Predicate that `g` has a reduced syllable presentation of length `m`. -/
def HasSyllableLength (i : ℕ) (g : SphericalTreeAut R.alphabet i) (m : ℕ) : Prop :=
  ∃ (h : R.alphabet i) (l : List (R.alphabet i × ℤ)),
    R.IsReducedSyllables i l ∧ l.length = m ∧ g = R.rootedHom i h * R.evalSyllables i l

theorem exists_hasSyllableLength (i : ℕ) {g : SphericalTreeAut R.alphabet i}
    (hg : g ∈ R.groupAt i) : ∃ m : ℕ, R.HasSyllableLength i g m :=
  let ⟨h, l, hred, heq⟩ := R.exists_reduced_presentation i hg
  ⟨l.length, h, l, hred, rfl, heq⟩

/-- Minimum $w$-length $L(g)$ among all reduced syllable presentations of $g \in G_i$ (and `0`
outside $G_i$). -/
noncomputable def wLength (i : ℕ) (g : SphericalTreeAut R.alphabet i) : ℕ := by
  classical
  exact if hg : g ∈ R.groupAt i then Nat.find (R.exists_hasSyllableLength i hg) else 0

theorem hasSyllableLength_wLength (i : ℕ) {g : SphericalTreeAut R.alphabet i}
    (hg : g ∈ R.groupAt i) : R.HasSyllableLength i g (R.wLength i g) := by
  classical
  unfold wLength; split_ifs; exact Nat.find_spec (R.exists_hasSyllableLength i hg)

theorem wLength_le_of_presentation (i : ℕ) {g : SphericalTreeAut R.alphabet i}
    (h : R.alphabet i) (l : List (R.alphabet i × ℤ))
    (hg_eq : g = R.rootedHom i h * R.evalSyllables i l) : R.wLength i g ≤ l.length := by
  have hg : g ∈ R.groupAt i :=
    hg_eq ▸ mul_mem (R.rootedHom_mem_groupAt i h) (R.evalSyllables_mem_groupAt i l)
  classical
  unfold wLength; split_ifs
  have hred : R.HasSyllableLength i g (R.reduceSyllables i l).length :=
    ⟨h, R.reduceSyllables i l, R.isReducedSyllables_reduceSyllables i l, rfl,
      by rw [R.evalSyllables_reduceSyllables, hg_eq]⟩
  exact (Nat.find_min' (R.exists_hasSyllableLength i hg) hred).trans
    (R.length_reduceSyllables_le i l)

theorem wLength_rootedHom (i : ℕ) (h : R.alphabet i) : R.wLength i (R.rootedHom i h) = 0 :=
  Nat.eq_zero_of_le_zero (R.wLength_le_of_presentation i h [] (by simp))

theorem wLength_eq_zero_iff_mem_rootedHom_range (i : ℕ) {g : SphericalTreeAut R.alphabet i}
    (hg : g ∈ R.groupAt i) : R.wLength i g = 0 ↔ g ∈ (R.rootedHom i).range := by
  refine ⟨fun h0 ↦ ?_, fun ⟨h, hh⟩ ↦ hh ▸ R.wLength_rootedHom i h⟩
  rcases R.hasSyllableLength_wLength i hg with ⟨h, l, _, hlen, rfl⟩
  rw [h0, List.length_eq_zero_iff] at hlen; subst hlen; exact ⟨h, by simp⟩

/-- Decomposing `(evalSyllables i l).restrictLetter β` into an $H_{i+1}$-element and a filtered
list of `wConj (i + 1)`-syllables coming from occurrences of `β⁻¹` in `l`. -/
theorem restrictLetter_evalSyllables_presentation (i : ℕ) (l : List (R.alphabet i × ℤ))
    (β : R.alphabet i) :
    ∃ (h' : R.alphabet (i + 1)) (l' : List (R.alphabet (i + 1) × ℤ)),
      l'.length = (l.filter fun s ↦ decide (s.1 = β⁻¹)).length ∧
      (R.evalSyllables i l).restrictLetter β =
        R.rootedHom (i + 1) h' * R.evalSyllables (i + 1) l' := by
  induction l with
  | nil => exact ⟨1, [], by simp, by simp⟩
  | cons s l ih =>
      rcases ih with ⟨h', l', hlen', ih_eq⟩
      rw [restrictLetter_evalSyllables_cons, ih_eq]
      by_cases hs : s.1 = β⁻¹
      · refine ⟨h', (h', s.2) :: l', by simp [hs, hlen'], ?_⟩
        rw [show s.1 * β = 1 by rw [hs, inv_mul_cancel], restrictLetter_directedAut_one,
          evalSyllables_cons]
        have hcomm : R.directedAut (i + 1) ^ s.2 * R.rootedHom (i + 1) h' =
            R.rootedHom (i + 1) h' * R.wConj (i + 1) h' ^ s.2 := by
          have hw : R.wConj (i + 1) h' = (R.rootedHom (i + 1) h')⁻¹ * R.directedAut (i + 1) *
              ((R.rootedHom (i + 1) h')⁻¹)⁻¹ := by simp [wConj_def]
          rw [hw, conj_zpow]; group
        rw [← mul_assoc, hcomm, mul_assoc]
      · rcases R.restrictLetter_directedAut_mem_rootedHom_range i
            (fun heq ↦ hs (eq_inv_of_mul_eq_one_left heq)) with ⟨a, ha⟩
        exact ⟨a ^ s.2 * h', l', by simp [hs, hlen'],
          by rw [← ha, ← map_zpow, ← mul_assoc, ← map_mul]⟩

theorem wLength_restrictLetter_evalSyllables_le (i : ℕ) (l : List (R.alphabet i × ℤ))
    (β : R.alphabet i) :
    R.wLength (i + 1) ((R.evalSyllables i l).restrictLetter β) ≤
      (l.filter fun s ↦ decide (s.1 = β⁻¹)).length :=
  let ⟨h', l', hlen', heq⟩ := R.restrictLetter_evalSyllables_presentation i l β
  hlen' ▸ R.wLength_le_of_presentation (i + 1) h' l' heq

private noncomputable def shiftConcatSyllables (i : ℕ) (h : R.alphabet i)
    (l : List (R.alphabet i × ℤ)) : ℕ → List (R.alphabet i × ℤ)
  | 0 => []
  | k + 1 => (shiftConcatSyllables i h l k).map (fun s ↦ (s.1 * h, s.2)) ++ l

private lemma evalSyllables_pow_presentation (i : ℕ) (h : R.alphabet i)
    (l : List (R.alphabet i × ℤ)) (k : ℕ) :
    (R.rootedHom i h * R.evalSyllables i l) ^ k =
      R.rootedHom i (h ^ k) * R.evalSyllables i (R.shiftConcatSyllables i h l k) := by
  induction k with
  | zero => simp [shiftConcatSyllables]
  | succ k ih =>
      rw [pow_succ, ih, shiftConcatSyllables, evalSyllables_append, pow_succ, map_mul, mul_assoc,
        ← mul_assoc (R.evalSyllables i _), R.evalSyllables_mul_rootedHom]
      group

private lemma mem_shiftConcatSyllables_iff (i : ℕ) (h : R.alphabet i)
    (l : List (R.alphabet i × ℤ)) (k : ℕ) {x : R.alphabet i × ℤ}
    (hx : x ∈ R.shiftConcatSyllables i h l k) :
    ∃ s ∈ l, ∃ t < k, x = (s.1 * h ^ t, s.2) := by
  induction k generalizing x with
  | zero => simp [shiftConcatSyllables] at hx
  | succ k ih =>
      rcases List.mem_append.mp hx with hy_map | hx_l
      · rcases List.mem_map.mp hy_map with ⟨y, hy, rfl⟩
        rcases ih hy with ⟨s, hs, t, ht, rfl⟩
        exact ⟨s, hs, t + 1, Nat.succ_lt_succ ht, by simp [pow_succ, mul_assoc]⟩
      · exact ⟨x, hx_l, 0, Nat.zero_lt_succ k, by simp⟩

private lemma count_filter_shiftConcatSyllables_eq_of_ne_one (i : ℕ) {h : R.alphabet i}
    (hh : h ≠ 1) (l : List (R.alphabet i × ℤ)) (β : R.alphabet i)
    [DecidablePred (· ∈ cubeLine (R.p i) (R.N i) h)] :
    ((R.shiftConcatSyllables i h l (R.p i)).filter fun s ↦ decide (s.1 = β⁻¹)).length =
      (l.filter fun s ↦ decide (s.1⁻¹ * β⁻¹ ∈ cubeLine (R.p i) (R.N i) h)).length := by
  have hstep : ∀ (k : ℕ) (α : R.alphabet i),
      ((R.shiftConcatSyllables i h l k).filter fun s ↦ decide (s.1 = α)).length =
        ∑ t ∈ Finset.range k, (l.filter fun s ↦ decide (s.1 * h ^ t = α)).length := by
    intro k; induction k with
    | zero => intro α; simp [shiftConcatSyllables]
    | succ k ihk =>
        intro α
        rw [shiftConcatSyllables, List.filter_append, List.length_append, List.filter_map,
          List.length_map, Finset.sum_range_succ']
        have hzero : (l.filter fun s ↦ decide (s.1 * h ^ 0 = α)).length =
            (l.filter fun s ↦ decide (s.1 = α)).length := by simp
        have hfg : (R.shiftConcatSyllables i h l k).filter
              ((fun s : R.alphabet i × ℤ ↦ decide (s.1 = α)) ∘ fun s ↦ (s.1 * h, s.2)) =
            (R.shiftConcatSyllables i h l k).filter fun s ↦ decide (s.1 = α * h⁻¹) :=
          List.filter_congr fun s _ ↦ by simp [eq_mul_inv_iff_mul_eq]
        rw [hzero, hfg, ihk (α * h⁻¹)]; congr 1
        refine Finset.sum_congr rfl fun t _ ↦ congrArg List.length (List.filter_congr fun s _ ↦ ?_)
        simp [pow_succ, mul_assoc, eq_mul_inv_iff_mul_eq]
  rw [hstep (R.p i) β⁻¹]; clear hstep
  have hord : orderOf h = R.p i := orderOf_diceCube_of_ne_one (R.prime_p i) hh
  induction l with
  | nil => simp
  | cons s m ihm =>
      have hsplit : (∑ t ∈ Finset.range (R.p i),
            ((s :: m).filter fun x ↦ decide (x.1 * h ^ t = β⁻¹)).length) =
          (∑ t ∈ Finset.range (R.p i), if s.1 * h ^ t = β⁻¹ then 1 else 0) +
            ∑ t ∈ Finset.range (R.p i),
              (m.filter fun x ↦ decide (x.1 * h ^ t = β⁻¹)).length := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases hst : s.1 * h ^ t = β⁻¹
        · simp [hst]; omega
        · simp [hst]
      rw [hsplit, ihm, List.filter_cons]
      by_cases hmem : s.1⁻¹ * β⁻¹ ∈ cubeLine (R.p i) (R.N i) h
      · simp only [hmem, decide_true, ↓reduceIte, List.length_cons]
        rcases (mem_cubeLine_iff (R.prime_p i) h (s.1⁻¹ * β⁻¹)).mp hmem with ⟨k, hk⟩
        have huniq : (∑ t ∈ Finset.range (R.p i), if s.1 * h ^ t = β⁻¹ then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single (k : ℕ)]
          · simp [show s.1 * h ^ (k : ℕ) = β⁻¹ by rw [← hk, ← mul_assoc, mul_inv_cancel, one_mul]]
          · intro t ht htk
            have ht_lt : t < R.p i := Finset.mem_range.mp ht
            have hne : s.1 * h ^ t ≠ β⁻¹ := fun heq ↦ htk <|
              pow_injOn_Iio_orderOf (x := h) (by simp [hord, ht_lt]) (by simp [hord, k.2]) <| by
                calc h ^ t = s.1⁻¹ * (s.1 * h ^ t) := by group
                  _ = h ^ (k : ℕ) := by rw [heq, hk]
            simp [hne]
          · exact fun hk_not ↦ absurd (Finset.mem_range.mpr k.2) hk_not
        omega
      · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hzero_sum : (∑ t ∈ Finset.range (R.p i), if s.1 * h ^ t = β⁻¹ then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun t _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (by
            rw [← heq, inv_mul_cancel_left]; exact pow_mem (self_mem_cubeLine _ _ h) t) hmem
        omega

private lemma wLength_pow_p_restrictLetter_le (i : ℕ) {h : R.alphabet i} (hh : h ≠ 1)
    (l : List (R.alphabet i × ℤ)) (β : R.alphabet i)
    [DecidablePred (· ∈ cubeLine (R.p i) (R.N i) h)] :
    R.wLength (i + 1) (((R.rootedHom i h * R.evalSyllables i l) ^ R.p i).restrictLetter β) ≤
      (l.filter fun s ↦ decide (s.1⁻¹ * β⁻¹ ∈ cubeLine (R.p i) (R.N i) h)).length := by
  have hpow : (R.rootedHom i h * R.evalSyllables i l) ^ R.p i =
      R.evalSyllables i (R.shiftConcatSyllables i h l (R.p i)) := by
    rw [R.evalSyllables_pow_presentation, R.alphabet_pow_p, map_one, one_mul]
  rw [hpow]
  exact (R.wLength_restrictLetter_evalSyllables_le i _ β).trans_eq
    (R.count_filter_shiftConcatSyllables_eq_of_ne_one i hh l β)

/-! ### Face-Restricted Dice Subgroups and Lucky-Roll Termination -/

/-- The face-restricted dice subgroup $\langle w_m, F \rangle \le G_m$ generated by $w_m$ and
the rooted automorphisms in a subgroup $F \le H_m$. -/
noncomputable def faceDiceSubgroup (m : ℕ) (F : Subgroup (R.alphabet m)) :
    Subgroup (SphericalTreeAut R.alphabet m) :=
  Subgroup.closure (insert (R.directedAut m) ((R.rootedHom m) '' (F : Set (R.alphabet m))))

theorem faceDiceSubgroup_def (m : ℕ) (F : Subgroup (R.alphabet m)) :
    R.faceDiceSubgroup m F =
      Subgroup.closure
        (insert (R.directedAut m) ((R.rootedHom m) '' (F : Set (R.alphabet m)))) := by rfl

theorem directedAut_mem_faceDiceSubgroup (m : ℕ) (F : Subgroup (R.alphabet m)) :
    R.directedAut m ∈ R.faceDiceSubgroup m F :=
  Subgroup.subset_closure (Set.mem_insert _ _)

theorem rootedHom_mem_faceDiceSubgroup (m : ℕ) {F : Subgroup (R.alphabet m)}
    {h : R.alphabet m} (hh : h ∈ F) : R.rootedHom m h ∈ R.faceDiceSubgroup m F :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨h, hh, rfl⟩)

theorem faceDiceSubgroup_le_groupAt (m : ℕ) (F : Subgroup (R.alphabet m)) :
    R.faceDiceSubgroup m F ≤ R.groupAt m := by
  rw [faceDiceSubgroup_def, Subgroup.closure_le]
  rintro g (rfl | ⟨h, _, rfl⟩); exacts [R.directedAut_mem_groupAt m, R.rootedHom_mem_groupAt m h]

private lemma exists_face_presentation (m : ℕ) (F : Subgroup (R.alphabet m))
    {g : SphericalTreeAut R.alphabet m} (hg : g ∈ R.faceDiceSubgroup m F) :
    ∃ (h : R.alphabet m) (l : List (R.alphabet m × ℤ)),
      h ∈ F ∧ (∀ s ∈ l, s.1 ∈ F) ∧ g = R.rootedHom m h * R.evalSyllables m l := by
  rw [R.faceDiceSubgroup_def m F] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | ⟨h, hh, rfl⟩
      · exact ⟨1, [(1, 1)], one_mem F,
          fun s hs ↦ by rcases List.mem_singleton.mp hs with rfl; exact one_mem F, by simp⟩
      · exact ⟨h, [], hh, fun _ hs ↦ absurd hs List.not_mem_nil, by simp⟩
  | one => exact ⟨1, [], one_mem F, fun _ hs ↦ absurd hs List.not_mem_nil, by simp⟩
  | mul _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨h₁, l₁, hh₁, hl₁, rfl⟩; rcases ih₂ with ⟨h₂, l₂, hh₂, hl₂, rfl⟩
      refine ⟨h₁ * h₂, l₁.map (fun s ↦ (s.1 * h₂, s.2)) ++ l₂, mul_mem hh₁ hh₂, ?_, ?_⟩
      · intro s hs; rcases List.mem_append.mp hs with hs₁ | hs₂
        · rcases List.mem_map.mp hs₁ with ⟨t, ht, rfl⟩; exact mul_mem (hl₁ t ht) hh₂
        · exact hl₂ s hs₂
      · rw [map_mul, evalSyllables_append, mul_assoc,
          ← mul_assoc (R.evalSyllables m l₁), R.evalSyllables_mul_rootedHom m l₁ h₂]; group
  | inv _ _ ih =>
      rcases ih with ⟨h, l, hh, hl, rfl⟩
      rcases R.exists_evalSyllables_inv m l with ⟨l_inv, hl_inv, heq_inv⟩
      refine ⟨h⁻¹, l_inv.map fun s ↦ (s.1 * h⁻¹, s.2), inv_mem hh, ?_, ?_⟩
      · intro s hs; rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
        rcases hl_inv t ht with ⟨u, hu, htu⟩
        exact mul_mem (htu ▸ hl u hu) (inv_mem hh)
      · rw [mul_inv_rev, heq_inv, ← map_inv, R.evalSyllables_mul_rootedHom m l_inv h⁻¹]

private lemma restrictLetter_evalSyllables_face (m : ℕ) (F : Subgroup (R.alphabet m))
    {l : List (R.alphabet m × ℤ)} (hl : ∀ s ∈ l, s.1 ∈ F) (β : R.alphabet m) :
    (β ∉ F → (R.evalSyllables m l).restrictLetter β ∈ (R.rootedHom (m + 1)).range) ∧
    (β ∈ F → (R.evalSyllables m l).restrictLetter β ∈
      R.faceDiceSubgroup (m + 1) (R.nextFace m F)) := by
  induction l with
  | nil => simp
  | cons s l ih =>
      have hsF : s.1 ∈ F := hl s List.mem_cons_self
      rcases ih (fun x hx ↦ hl x (List.mem_cons_of_mem s hx)) with ⟨ih_out, ih_in⟩
      rw [restrictLetter_evalSyllables_cons]
      refine ⟨fun hβ ↦ ?_, fun hβ ↦ ?_⟩
      · have hne1 : s.1 * β ≠ 1 := fun heq ↦ hβ (eq_inv_of_mul_eq_one_right heq ▸ inv_mem hsF)
        exact mul_mem (zpow_mem (R.restrictLetter_directedAut_mem_rootedHom_range m hne1) s.2)
          (ih_out hβ)
      · have hprodF : s.1 * β ∈ F := mul_mem hsF hβ
        have hfactor : (R.directedAut m).restrictLetter (s.1 * β) ∈
            R.faceDiceSubgroup (m + 1) (R.nextFace m F) := by
          by_cases h1 : s.1 * β = 1
          · rw [h1, restrictLetter_directedAut_one]; exact R.directedAut_mem_faceDiceSubgroup _ _
          · rcases R.restrictLetter_directedAut_mem_rootedHom_nextFace m hprodF h1 with ⟨a, ha, hq⟩
            exact hq ▸ R.rootedHom_mem_faceDiceSubgroup (m + 1) ha
        exact mul_mem (zpow_mem hfactor s.2) (ih_in hβ)

private lemma pow_p_presentation_sections_of_mem_subgroup (m : ℕ) (F : Subgroup (R.alphabet m))
    {h : R.alphabet m} (hh : h ∈ F) {l : List (R.alphabet m × ℤ)} (hl : ∀ s ∈ l, s.1 ∈ F) :
    let g := R.rootedHom m h * R.evalSyllables m l
    (g ^ R.p m).firstLevelPerm = 1 ∧
      (∀ β : R.alphabet m, β ∉ F →
        (g ^ R.p m).restrictLetter β ∈ (R.rootedHom (m + 1)).range) ∧
      (∀ β : R.alphabet m, β ∈ F →
        (g ^ R.p m).restrictLetter β ∈ R.faceDiceSubgroup (m + 1) (R.nextFace m F)) := by
  intro g
  have hpow : g ^ R.p m = R.evalSyllables m (R.shiftConcatSyllables m h l (R.p m)) := by
    rw [R.evalSyllables_pow_presentation, R.alphabet_pow_p, map_one, one_mul]
  have hshift : ∀ x ∈ R.shiftConcatSyllables m h l (R.p m), x.1 ∈ F := fun x hx ↦ by
    rcases R.mem_shiftConcatSyllables_iff m h l (R.p m) hx with ⟨s, hs, t, _, rfl⟩
    exact mul_mem (hl s hs) (pow_mem hh t)
  rw [hpow]
  exact ⟨R.firstLevelPerm_evalSyllables m _,
    fun β hβ ↦ (R.restrictLetter_evalSyllables_face m F hshift β).1 hβ,
    fun β hβ ↦ (R.restrictLetter_evalSyllables_face m F hshift β).2 hβ⟩

private lemma faceDiceSubgroup_bot_pow_prod_primes {P : Finset ℕ} (hpP : ∀ k, R.p k ∈ P)
    (m : ℕ) {g : SphericalTreeAut R.alphabet m} (hg : g ∈ R.faceDiceSubgroup m ⊥) :
    g ^ (∏ r ∈ P, r) = 1 := by
  have hle : R.faceDiceSubgroup m ⊥ ≤ Subgroup.zpowers (R.directedAut m) := by
    rw [faceDiceSubgroup_def, Subgroup.closure_le]
    rintro x (rfl | ⟨h, hh, rfl⟩)
    · exact Subgroup.mem_zpowers _
    · rw [Subgroup.mem_bot.mp hh, map_one]; exact one_mem _
  rcases Subgroup.mem_zpowers_iff.mp (hle hg) with ⟨z, rfl⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    R.directedAut_pow_prod_primes hpP m, one_zpow]

private lemma eq_one_of_firstLevelPerm_eq_one_and_sections_pow_eq_one (m : ℕ)
    {g : SphericalTreeAut R.alphabet m} (hperm : g.firstLevelPerm = 1) {E : ℕ}
    (hsec : ∀ β : R.alphabet m, g.restrictLetter β ^ E = 1) : g ^ E = 1 := by
  refine SphericalTreeAut.ext_wreath (by simp [hperm]) fun β ↦ ?_
  rw [SphericalTreeAut.restrictLetter_pow_of_firstLevelPerm_eq_one hperm, hsec β,
    SphericalTreeAut.one_restrictLetter]

private lemma rootedHom_range_pow_eq_one_of_p_dvd (m : ℕ) {E : ℕ} (hdvd : R.p m ∣ E)
    {g : SphericalTreeAut R.alphabet m} (hg : g ∈ (R.rootedHom m).range) : g ^ E = 1 := by
  rcases hg with ⟨h, rfl⟩; rcases hdvd with ⟨k, rfl⟩
  rw [pow_mul, R.rootedHom_pow_p m h, one_pow]

private lemma faceSeq_succ_shift_eq_bot (s m : ℕ) (G₀ : Subgroup (R.alphabet m))
    (hbot : R.faceSeq m G₀ (s + 1) = ⊥) :
    R.faceSeq (m + 1) (R.nextFace m G₀) s = ⊥ := by
  have hheq : ∀ t : ℕ, HEq (R.faceSeq (m + 1) (R.nextFace m G₀) t) (R.faceSeq m G₀ (t + 1)) := by
    intro t; induction t with
    | zero => simp
    | succ t iht =>
        have hnext : ∀ (n₁ n₂ : ℕ), n₁ = n₂ → ∀ (H₁ : Subgroup (R.alphabet n₁))
            (H₂ : Subgroup (R.alphabet n₂)),
            HEq H₁ H₂ → HEq (R.nextFace n₁ H₁) (R.nextFace n₂ H₂) := by
          rintro n₁ _ rfl H₁ H₂ hH; cases eq_of_heq hH; rfl
        simpa only [faceSeq_succ] using hnext _ _ (by omega) _ _ iht
  have hbot_gen : ∀ (n₁ n₂ : ℕ), n₁ = n₂ →
      HEq (⊥ : Subgroup (R.alphabet n₁)) (⊥ : Subgroup (R.alphabet n₂)) := by rintro _ _ rfl; rfl
  exact eq_of_heq ((hheq s).trans ((heq_of_eq hbot).trans (hbot_gen _ _ (by omega))))

private lemma faceDiceSubgroup_pow_eq_one_of_faceSeq_eq_bot {P : Finset ℕ}
    (hpP : ∀ n, R.p n ∈ P) :
    ∀ (k i : ℕ) (F₀ : Subgroup (R.alphabet i)),
      R.faceSeq i F₀ k = ⊥ → ∀ g ∈ R.faceDiceSubgroup i F₀,
        g ^ ((∏ t ∈ Finset.range k, R.p (i + t)) * ∏ r ∈ P, r) = 1
  | 0, i, F₀, hbot, g, hg => by
      rw [faceSeq_zero] at hbot; subst hbot
      simpa using R.faceDiceSubgroup_bot_pow_prod_primes hpP i hg
  | k + 1, i, F₀, hbot, g, hg => by
      rcases R.exists_face_presentation i F₀ hg with ⟨h, l, hh, hl, rfl⟩
      rcases R.pow_p_presentation_sections_of_mem_subgroup i F₀ hh hl with ⟨hperm, hout, hin⟩
      have hbot' := R.faceSeq_succ_shift_eq_bot k i F₀ hbot
      let E' := (∏ t ∈ Finset.range k, R.p (i + 1 + t)) * ∏ r ∈ P, r
      have hdvd_p : R.p (i + 1) ∣ E' :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id (hpP (i + 1))) _
      have hkill : ((R.rootedHom i h * R.evalSyllables i l) ^ R.p i) ^ E' = 1 := by
        refine R.eq_one_of_firstLevelPerm_eq_one_and_sections_pow_eq_one i hperm fun β ↦ ?_
        by_cases hβ : β ∈ F₀
        · exact faceDiceSubgroup_pow_eq_one_of_faceSeq_eq_bot hpP k (i + 1)
            (R.nextFace i F₀) hbot' _ (hin β hβ)
        · exact R.rootedHom_range_pow_eq_one_of_p_dvd (i + 1) hdvd_p (hout β hβ)
      have hexp : (∏ t ∈ Finset.range (k + 1), R.p (i + t)) * (∏ r ∈ P, r) = R.p i * E' := by
        rw [Finset.prod_range_succ', add_zero, mul_comm _ (R.p i), mul_assoc]
        congr 2; refine Finset.prod_congr rfl fun t _ ↦ ?_; rw [Nat.add_right_comm, Nat.add_assoc]
      rw [hexp, pow_mul, hkill]

private lemma exists_pow_eq_one_of_lucky_single_line {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime) (hpP : ∀ n, R.p n ∈ P) (i : ℕ) (hlucky : IsLuckyD R i)
    {h : R.alphabet i} (hh : h ≠ 1) (α₀ : R.alphabet i) (l : List (R.alphabet i × ℤ))
    (hline : ∀ s ∈ l, s.1 * α₀⁻¹ ∈ cubeLine (R.p i) (R.N i) h) :
    ∃ E : ℕ, IsPrimeSetProduct P E ∧ (R.rootedHom i h * R.evalSyllables i l) ^ E = 1 := by
  let l₀ := l.map fun s ↦ (s.1 * α₀⁻¹, s.2)
  let g₀ := R.rootedHom i h * R.evalSyllables i l₀
  have hg₀_mem : g₀ ∈ R.faceDiceSubgroup i (cubeLine (R.p i) (R.N i) h) := by
    refine mul_mem (R.rootedHom_mem_faceDiceSubgroup i (self_mem_cubeLine _ _ h)) ?_
    have hl₀_mem : ∀ mList : List (R.alphabet i × ℤ),
        (∀ s ∈ mList, s.1 ∈ cubeLine (R.p i) (R.N i) h) →
        R.evalSyllables i mList ∈ R.faceDiceSubgroup i (cubeLine (R.p i) (R.N i) h) := by
      intro mList hmList; induction mList with
      | nil => simp
      | cons s mList ihm =>
          have hs_line := hmList s List.mem_cons_self
          have hs_mem : R.wConj i s.1 ∈ R.faceDiceSubgroup i (cubeLine (R.p i) (R.N i) h) := by
            rw [wConj_def]
            exact mul_mem (mul_mem (inv_mem (R.rootedHom_mem_faceDiceSubgroup i hs_line))
              (R.directedAut_mem_faceDiceSubgroup i _))
              (R.rootedHom_mem_faceDiceSubgroup i hs_line)
          exact mul_mem (zpow_mem hs_mem s.2)
            (ihm fun x hx ↦ hmList x (List.mem_cons_of_mem s hx))
    exact hl₀_mem l₀ fun s hs ↦ by rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩; exact hline t ht
  rcases (isLuckyD_iff R i).mp hlucky h hh with ⟨k, hk_empty⟩
  have hbot := R.faceSeq_succ_eq_bot_of_definingInFace_eq_empty i _ hk_empty
  let E := (∏ t ∈ Finset.range (k + 1), R.p (i + t)) * ∏ r ∈ P, r
  have hE_prod : IsPrimeSetProduct P E :=
    (isPrimeSetProduct_prod _ fun t _ ↦
      isPrimeSetProduct_prime_of_mem (R.prime_p (i + t)) (hpP (i + t))).mul
      (isPrimeSetProduct_prod_primes hP)
  have hg₀_kill := R.faceDiceSubgroup_pow_eq_one_of_faceSeq_eq_bot hpP (k + 1) i _ hbot g₀ hg₀_mem
  have hconj_eq : R.rootedHom i h * R.evalSyllables i l =
      (R.rootedHom i α₀)⁻¹ * g₀ * (R.rootedHom i α₀)⁻¹⁻¹ := by
    have hcomm : (R.rootedHom i α₀)⁻¹ * R.rootedHom i h * R.rootedHom i α₀ = R.rootedHom i h := by
      rw [← map_inv, ← map_mul, ← map_mul]; congr 1; rw [mul_comm _ h, inv_mul_cancel_right]
    have hl_map : l₀.map (fun s ↦ (s.1 * α₀, s.2)) = l := by
      simp [l₀, List.map_map, Function.comp_def]
    calc R.rootedHom i h * R.evalSyllables i l
        = ((R.rootedHom i α₀)⁻¹ * R.rootedHom i h * R.rootedHom i α₀) *
            ((R.rootedHom i α₀)⁻¹ * R.evalSyllables i l₀ * R.rootedHom i α₀) := by
              rw [hcomm, R.evalSyllables_conj_rootedHom, hl_map]
      _ = (R.rootedHom i α₀)⁻¹ * g₀ * (R.rootedHom i α₀)⁻¹⁻¹ := by simp [g₀]; group
  exact ⟨E, hE_prod, by rw [hconj_eq, conj_pow, hg₀_kill, mul_one, mul_inv_cancel]⟩

/-! ### Case 2 Reduction and Double Induction for Periodicity -/

private lemma eq_singleton_of_isChain_ne_of_forall_fst_eq {α : Type*}
    {l : List (α × ℤ)} (hne : l ≠ []) (hchain : List.IsChain (fun s₁ s₂ ↦ s₁.1 ≠ s₂.1) l)
    {c : α} (hall : ∀ s ∈ l, s.1 = c) : ∃ n : ℤ, l = [(c, n)] := by
  cases l with
  | nil => exact absurd rfl hne
  | cons s₁ l' =>
      cases l' with
      | nil => have hs₁ := hall s₁ List.mem_cons_self; exact ⟨s₁.2, by cases s₁; subst hs₁; rfl⟩
      | cons s₂ _ =>
          exact absurd ((hall s₁ List.mem_cons_self).trans
            (hall s₂ (List.mem_cons_of_mem s₁ List.mem_cons_self)).symm)
            (List.isChain_cons_cons.mp hchain).1

private lemma forall_mem_of_length_filter_eq {α : Type*} {p : α → Bool} {l : List α}
    (hlen : (l.filter p).length = l.length) : ∀ x ∈ l, p x = true := by
  induction l with
  | nil => intro _ hx; exact absurd hx List.not_mem_nil
  | cons a l ih =>
      rw [List.filter_cons] at hlen
      by_cases ha : p a = true
      · simp only [ha, ↓reduceIte, List.length_cons] at hlen
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        exacts [ha, ih (Nat.succ.inj hlen) x hx']
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlen
        have := List.length_filter_le p l; omega

private lemma exists_pow_eq_one_of_sections {P : Finset ℕ} (i : ℕ)
    {g : SphericalTreeAut R.alphabet i} (hperm : g.firstLevelPerm = 1)
    (hsec : ∀ β : R.alphabet i, ∃ E : ℕ, IsPrimeSetProduct P E ∧ g.restrictLetter β ^ E = 1) :
    ∃ E : ℕ, IsPrimeSetProduct P E ∧ g ^ E = 1 := by
  classical
  have hfin : Finite (R.alphabet i) := R.finite_alphabet i
  let _ : Fintype (R.alphabet i) := Fintype.ofFinite (R.alphabet i)
  choose E hE_prod hE_pow using hsec
  refine ⟨∏ β : R.alphabet i, E β, isPrimeSetProduct_prod Finset.univ fun β _ ↦ hE_prod β,
    R.eq_one_of_firstLevelPerm_eq_one_and_sections_pow_eq_one i hperm fun β ↦ ?_⟩
  rcases Finset.dvd_prod_of_mem E (Finset.mem_univ β) with ⟨c, hc⟩
  rw [hc, pow_mul, hE_pow β, one_pow]

private lemma exists_pow_eq_one_case_two {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime) (hpP : ∀ n, R.p n ∈ P) {m : ℕ} (hm_pos : 0 < m)
    (ihm : ∀ m' < m, ∀ i : ℕ, ∀ g ∈ R.groupAt i, R.wLength i g = m' →
      ∃ E : ℕ, IsPrimeSetProduct P E ∧ g ^ E = 1)
    (i : ℕ) {l : List (R.alphabet i × ℤ)} (hred : R.IsReducedSyllables i l)
    (hlen_m : l.length = m) :
    ∃ E : ℕ, IsPrimeSetProduct P E ∧ R.evalSyllables i l ^ E = 1 := by
  by_cases hall_lt : ∀ β : R.alphabet i,
      R.wLength (i + 1) ((R.evalSyllables i l).restrictLetter β) < m
  · exact R.exists_pow_eq_one_of_sections i (R.firstLevelPerm_evalSyllables i l) fun β ↦
      ihm _ (hall_lt β) (i + 1) _
        (R.restrictLetter_mem_groupAt_succ i (R.evalSyllables_mem_groupAt i l) β) rfl
  · push Not at hall_lt; rcases hall_lt with ⟨β, hge⟩
    have hle := R.wLength_restrictLetter_evalSyllables_le i l β
    have hfilt_le := List.length_filter_le (fun s : R.alphabet i × ℤ ↦ decide (s.1 = β⁻¹)) l
    have hfilt_eq : (l.filter fun s ↦ decide (s.1 = β⁻¹)).length = l.length := by omega
    have hall_β : ∀ s ∈ l, s.1 = β⁻¹ := fun s hs ↦
      of_decide_eq_true (forall_mem_of_length_filter_eq hfilt_eq s hs)
    have hl_ne : l ≠ [] := by intro he; rw [he] at hlen_m; simp at hlen_m; omega
    rcases eq_singleton_of_isChain_ne_of_forall_fst_eq hl_ne hred.2 hall_β with ⟨n, rfl⟩
    refine ⟨∏ r ∈ P, r, isPrimeSetProduct_prod_primes hP, ?_⟩
    rw [evalSyllables_cons, evalSyllables_nil, mul_one, ← zpow_natCast, ← zpow_mul, mul_comm,
      zpow_mul, zpow_natCast, R.wConj_pow_prod_primes hpP i β⁻¹, one_zpow]

private lemma exists_primeSetProduct_pow_eq_one {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime) (hpP : ∀ n, R.p n ∈ P)
    (hlucky : ∀ n : ℕ, ∃ k ≥ n, IsLuckyD R k) :
    ∀ (m i : ℕ) (g : SphericalTreeAut R.alphabet i),
      g ∈ R.groupAt i → R.wLength i g = m →
      ∃ E : ℕ, IsPrimeSetProduct P E ∧ g ^ E = 1 := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ihm =>
      by_cases hm0 : m = 0
      · subst hm0; intro i g hg hw0
        rcases (R.wLength_eq_zero_iff_mem_rootedHom_range i hg).mp hw0 with ⟨h, rfl⟩
        exact ⟨R.p i, isPrimeSetProduct_prime_of_mem (R.prime_p i) (hpP i), R.rootedHom_pow_p i h⟩
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        intro i₀ g₀ hg₀ hwm₀
        rcases hlucky i₀ with ⟨k_lucky, hik, hkl⟩
        suffices hinner : ∀ d i, i + d = k_lucky → ∀ g ∈ R.groupAt i, R.wLength i g = m →
            ∃ E : ℕ, IsPrimeSetProduct P E ∧ g ^ E = 1 from
          hinner (k_lucky - i₀) i₀ (by omega) g₀ hg₀ hwm₀
        intro d; induction d using Nat.strong_induction_on with
        | ind d ihd =>
            intro i hid g hg hwm
            classical
            rcases R.hasSyllableLength_wLength i hg with ⟨h, l, hred, hlen, rfl⟩
            have hlen_m : l.length = m := hlen.trans hwm
            by_cases hh1 : h = 1
            · subst hh1; rw [map_one, one_mul]
              exact R.exists_pow_eq_one_case_two hP hpP hm_pos ihm i hred hlen_m
            · let gp := (R.rootedHom i h * R.evalSyllables i l) ^ R.p i
              have hgp_mem : gp ∈ R.groupAt i :=
                pow_mem (mul_mem (R.rootedHom_mem_groupAt i h) (R.evalSyllables_mem_groupAt i l)) _
              have hgp_perm : gp.firstLevelPerm = 1 := by
                have hgp_eq : gp = R.evalSyllables i (R.shiftConcatSyllables i h l (R.p i)) := by
                  dsimp only [gp]
                  rw [R.evalSyllables_pow_presentation, R.alphabet_pow_p, map_one, one_mul]
                rw [hgp_eq]; exact R.firstLevelPerm_evalSyllables i _
              have hlift : (∀ β : R.alphabet i,
                    ∃ E : ℕ, IsPrimeSetProduct P E ∧ gp.restrictLetter β ^ E = 1) →
                  ∃ E : ℕ, IsPrimeSetProduct P E ∧
                    (R.rootedHom i h * R.evalSyllables i l) ^ E = 1 := by
                intro hsec
                rcases R.exists_pow_eq_one_of_sections i hgp_perm hsec with ⟨E, hE_prod, hE_pow⟩
                exact ⟨R.p i * E,
                  (isPrimeSetProduct_prime_of_mem (R.prime_p i) (hpP i)).mul hE_prod,
                  by rw [pow_mul, hE_pow]⟩
              by_cases hd0 : d = 0
              · have hik_eq : i = k_lucky := by omega
                by_cases hall_lt : ∀ β : R.alphabet i, R.wLength (i + 1) (gp.restrictLetter β) < m
                · exact hlift fun β ↦ ihm _ (hall_lt β) (i + 1) _
                    (R.restrictLetter_mem_groupAt_succ i hgp_mem β) rfl
                · push Not at hall_lt; rcases hall_lt with ⟨β₀, hge⟩
                  have hle := R.wLength_pow_p_restrictLetter_le i hh1 l β₀
                  have hfilt_le := List.length_filter_le
                    (fun s : R.alphabet i × ℤ ↦
                      decide (s.1⁻¹ * β₀⁻¹ ∈ cubeLine (R.p i) (R.N i) h)) l
                  have hfilt_eq :
                      (l.filter fun s ↦
                        decide (s.1⁻¹ * β₀⁻¹ ∈ cubeLine (R.p i) (R.N i) h)).length = l.length := by
                    change R.wLength (i + 1) (gp.restrictLetter β₀) ≤ _ at hle; omega
                  have hline : ∀ s ∈ l, s.1 * (β₀⁻¹)⁻¹ ∈ cubeLine (R.p i) (R.N i) h :=
                    fun s hs ↦ by
                      have hm := of_decide_eq_true (forall_mem_of_length_filter_eq hfilt_eq s hs)
                      simpa [mul_inv_rev, mul_comm] using inv_mem hm
                  exact R.exists_pow_eq_one_of_lucky_single_line hP hpP i (hik_eq ▸ hkl)
                    hh1 β₀⁻¹ l hline
              · refine hlift fun β ↦ ?_
                have hle : R.wLength (i + 1) (gp.restrictLetter β) ≤ m :=
                  (R.wLength_pow_p_restrictLetter_le i hh1 l β).trans
                    ((List.length_filter_le _ l).trans_eq hlen_m)
                rcases lt_or_eq_of_le hle with hlt | heq
                · exact ihm _ hlt (i + 1) _ (R.restrictLetter_mem_groupAt_succ i hgp_mem β) rfl
                · exact ihd (d - 1) (by omega) (i + 1) (by omega) _
                    (R.restrictLetter_mem_groupAt_succ i hgp_mem β) heq

end DiceRoll

/-! ### Finite Generation and Infiniteness of General Dice Groups -/

/-- Every level-`i` dice group $G_i = \langle w_i, A_i \rangle$ is finitely generated. -/
theorem diceGroupAt_fg (R : DiceRoll) (i : ℕ) : Group.FG (R.groupAt i) := by
  rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff]
  refine ⟨insert (R.directedAut i) (R.basisAutSet i), (R.groupAt_def i).symm, ?_⟩
  rw [R.basisAutSet_def i]
  exact Set.Finite.insert (R.directedAut i) (Set.finite_range (R.basisAut i))

/-- Every dice group $G = \langle w_0, A_0 \rangle$ is finitely generated. -/
theorem diceGroup_fg (R : DiceRoll) : Group.FG R.group := by
  rw [R.group_def]; exact diceGroupAt_fg R 0

/-- Surjective section homomorphism $\mathrm{St}_{G_i}(1) \twoheadrightarrow G_{i+1}$ sending
$g \mapsto g|_{1_i}$. -/
noncomputable def restrictOneStabilizerHom (R : DiceRoll) (i : ℕ) :
    SphericalTreeAut.levelStabilizer (R.groupAt i) 1 →* R.groupAt (i + 1) where
  toFun g :=
    ⟨g.1.restrictLetter 1,
      R.restrictLetter_mem_groupAt_succ i
        (SphericalTreeAut.mem_levelStabilizer_one_iff.mp g.2).1 1⟩
  map_one' := by ext; simp
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    have hperm₂ := (SphericalTreeAut.mem_levelStabilizer_one_iff.mp g₂.2).2
    change (g₁.1 * g₂.1).restrictLetter 1 = g₁.1.restrictLetter 1 * g₂.1.restrictLetter 1
    rw [SphericalTreeAut.restrictLetter_mul, hperm₂, Equiv.Perm.one_apply]

theorem restrictOneStabilizerHom_surjective (R : DiceRoll) (i : ℕ) :
    Function.Surjective (restrictOneStabilizerHom R i) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  intro x _
  suffices hsub :
      R.groupAt (i + 1) ≤ (restrictOneStabilizerHom R i).range.map (R.groupAt (i + 1)).subtype by
    rcases hsub x.2 with ⟨y, hy, hy_eq⟩; exact Subtype.ext hy_eq ▸ hy
  conv_lhs => rw [R.groupAt_def (i + 1)]
  rw [Subgroup.closure_le]
  intro g hg
  rcases Set.mem_insert_iff.mp hg with rfl | hg_basis
  · let w : SphericalTreeAut.levelStabilizer (R.groupAt i) 1 :=
      ⟨R.directedAut i, SphericalTreeAut.mem_levelStabilizer_one_iff.mpr
        ⟨R.directedAut_mem_groupAt i, R.firstLevelPerm_directedAut i⟩⟩
    exact ⟨restrictOneStabilizerHom R i w, ⟨w, rfl⟩, R.restrictLetter_directedAut_one i⟩
  · rcases (R.mem_basisAutSet_iff (i + 1) g).mp hg_basis with ⟨j, rfl⟩
    let v : SphericalTreeAut.levelStabilizer (R.groupAt i) 1 :=
      ⟨R.wConj i (R.y i j), SphericalTreeAut.mem_levelStabilizer_one_iff.mpr
        ⟨R.wConj_mem_groupAt i (R.y i j), R.firstLevelPerm_wConj i (R.y i j)⟩⟩
    refine ⟨restrictOneStabilizerHom R i v, ⟨v, rfl⟩, ?_⟩
    change (R.wConj i (R.y i j)).restrictLetter 1 = R.basisAut (i + 1) j
    rw [R.restrictLetter_wConj i (R.y i j) 1, mul_one, R.restrictLetter_directedAut_y i j]

private lemma finite_succ_and_natCard_lt_of_finite (R : DiceRoll) (m : ℕ)
    (hfin : Finite (R.groupAt m)) :
    Finite (R.groupAt (m + 1)) ∧ Nat.card (R.groupAt (m + 1)) < Nat.card (R.groupAt m) := by
  let S := SphericalTreeAut.levelStabilizer (R.groupAt m) 1
  have hle : S ≤ R.groupAt m := fun _ hg ↦
    (SphericalTreeAut.mem_levelStabilizer_one_iff.mp hg).1
  let incl : S → R.groupAt m := fun x ↦ ⟨x.1, hle x.2⟩
  have hincl_inj : Function.Injective incl := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : R.groupAt m ↦ z.1) h)
  have hS_fin : Finite S := Finite.of_injective incl hincl_inj
  have hsucc_fin : Finite (R.groupAt (m + 1)) :=
    Finite.of_surjective (restrictOneStabilizerHom R m) (restrictOneStabilizerHom_surjective R m)
  refine ⟨hsucc_fin, ?_⟩
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (R.groupAt m) := Fintype.ofFinite (R.groupAt m)
  let _ : Fintype (R.groupAt (m + 1)) := Fintype.ofFinite (R.groupAt (m + 1))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hcard_le : Fintype.card (R.groupAt (m + 1)) ≤ Fintype.card S :=
    Fintype.card_le_of_surjective (restrictOneStabilizerHom R m)
      (restrictOneStabilizerHom_surjective R m)
  have hnot_surj : ¬ Function.Surjective incl := by
    intro hsurj
    let j₀ : Fin (R.N m) := ⟨0, R.pos_N m⟩
    rcases hsurj ⟨R.basisAut m j₀, R.basisAut_mem_groupAt m j₀⟩ with ⟨x, hx⟩
    have hx_val : x.1 = R.basisAut m j₀ := congrArg (fun z : R.groupAt m ↦ z.1) hx
    have hperm := (SphericalTreeAut.mem_levelStabilizer_one_iff.mp (hx_val ▸ x.2)).2
    rw [R.firstLevelPerm_basisAut m j₀] at hperm
    exact cubeBasis_ne_one (R.prime_p m) j₀ (by simpa using Equiv.congr_fun hperm 1)
  exact lt_of_le_of_lt hcard_le <| lt_of_le_of_ne (Fintype.card_le_of_injective incl hincl_inj)
    fun heq ↦ hnot_surj (((Fintype.bijective_iff_injective_and_card incl).mpr ⟨hincl_inj, heq⟩).2)

/-- Every level-`i` dice group $G_i$ is infinite (without any finiteness or lucky-roll
assumptions on the prime sequence). -/
theorem diceGroupAt_infinite (R : DiceRoll) (i : ℕ) : Infinite (R.groupAt i) := by
  have hnot_fin : ∀ (n m : ℕ), Finite (R.groupAt m) → Nat.card (R.groupAt m) ≤ n → False := by
    intro n; induction n with
    | zero => intro m hfin hle; have hpos : 0 < Nat.card (R.groupAt m) := Nat.card_pos; omega
    | succ n ihn =>
        intro m hfin hle
        rcases finite_succ_and_natCard_lt_of_finite R m hfin with ⟨hfin_succ, hlt⟩
        exact ihn (m + 1) hfin_succ (by omega)
  by_contra hnot_inf
  rw [not_infinite_iff_finite] at hnot_inf
  exact hnot_fin (Nat.card (R.groupAt i)) i hnot_inf le_rfl

/-- Every dice group $G = G_0$ is infinite. -/
theorem diceGroup_infinite (R : DiceRoll) : Infinite R.group := by
  rw [R.group_def]; exact diceGroupAt_infinite R 0

/-! ### Main Periodicity Theorem and Lucky-Condition Corollaries -/

/-- Main periodicity theorem at level `i`: if all primes $p_n$ belong to a finite set `P` of
primes and the dice roll satisfies condition **D** at infinitely many steps, then $G_i$ is periodic
and the order of every element is a product of primes from `P`. -/
theorem diceGroupAt_periodic (R : DiceRoll) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hpP : ∀ n : ℕ, R.p n ∈ P)
    (hlucky : ∀ n : ℕ, ∃ k ≥ n, IsLuckyD R k) (i : ℕ) :
    IsMulTorsion (R.groupAt i) ∧ ∀ g : R.groupAt i, IsPrimeSetProduct P (orderOf g) := by
  have hall : ∀ g : R.groupAt i, IsOfFinOrder g ∧ IsPrimeSetProduct P (orderOf g) := fun g ↦ by
    rcases R.exists_primeSetProduct_pow_eq_one hP hpP hlucky (R.wLength i g.1) i g.1 g.2 rfl with
      ⟨E, hE_prod, hE_pow⟩
    exact isOfFinOrder_and_isPrimeSetProduct_orderOf_of_pow_eq_one hE_prod
      (Subtype.ext (by simpa using hE_pow))
  exact ⟨fun g ↦ (hall g).1, fun g ↦ (hall g).2⟩

/-- Main periodicity theorem for the dice group $G = \langle w_0, A_0 \rangle$: if all primes
$p_i$ belong to a finite set `P` of primes and the dice roll is lucky (condition **D**) at
infinitely many steps, then $G$ is periodic and element periods are products of primes from `P`. -/
theorem diceGroup_periodic (R : DiceRoll) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hpP : ∀ i : ℕ, R.p i ∈ P)
    (hlucky : ∀ n : ℕ, ∃ i ≥ n, IsLuckyD R i) :
    IsMulTorsion R.group ∧ ∀ g : R.group, IsPrimeSetProduct P (orderOf g) := by
  rw [R.group_def]; exact diceGroupAt_periodic R P hP hpP hlucky 0

/-- Periodicity of $G$ when lucky condition **DD** holds at infinitely many steps. -/
theorem diceGroup_periodic_of_isLuckyDD (R : DiceRoll) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hpP : ∀ i : ℕ, R.p i ∈ P) (hlucky : ∀ n : ℕ, ∃ i ≥ n, IsLuckyDD R i) :
    IsMulTorsion R.group ∧ ∀ g : R.group, IsPrimeSetProduct P (orderOf g) :=
  diceGroup_periodic R P hP hpP fun n ↦ let ⟨i, hi, h⟩ := hlucky n; ⟨i, hi, h.isLuckyD⟩

/-- Periodicity of $G$ when lucky condition **DDmax** holds at infinitely many steps. -/
theorem diceGroup_periodic_of_isLuckyDDMax (R : DiceRoll) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hpP : ∀ i : ℕ, R.p i ∈ P) (hlucky : ∀ n : ℕ, ∃ i ≥ n, IsLuckyDDMax R i) :
    IsMulTorsion R.group ∧ ∀ g : R.group, IsPrimeSetProduct P (orderOf g) :=
  diceGroup_periodic R P hP hpP fun n ↦ let ⟨i, hi, h⟩ := hlucky n; ⟨i, hi, h.isLuckyD⟩

/-- Periodicity of $G$ when lucky condition **DDmax-1** holds at infinitely many steps. -/
theorem diceGroup_periodic_of_isLuckyDDMax1 (R : DiceRoll) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hpP : ∀ i : ℕ, R.p i ∈ P) (hlucky : ∀ n : ℕ, ∃ i ≥ n, IsLuckyDDMax1 R i) :
    IsMulTorsion R.group ∧ ∀ g : R.group, IsPrimeSetProduct P (orderOf g) :=
  diceGroup_periodic R P hP hpP fun n ↦ let ⟨i, hi, h⟩ := hlucky n; ⟨i, hi, h.isLuckyD⟩

/-- Periodicity of $G$ when lucky condition **DDmin** holds at infinitely many steps. -/
theorem diceGroup_periodic_of_isLuckyDDMin (R : DiceRoll) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hpP : ∀ i : ℕ, R.p i ∈ P) (hlucky : ∀ n : ℕ, ∃ i ≥ n, IsLuckyDDMin R i) :
    IsMulTorsion R.group ∧ ∀ g : R.group, IsPrimeSetProduct P (orderOf g) :=
  diceGroup_periodic R P hP hpP fun n ↦ let ⟨i, hi, h⟩ := hlucky n; ⟨i, hi, h.isLuckyD⟩

end Papers.arxiv_2504_00838
