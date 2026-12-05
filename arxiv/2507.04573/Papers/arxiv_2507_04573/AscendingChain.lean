module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Fathi, "A new characterization of the
   weakly Laskerian (FSF) modules", arXiv:2507.04573 (v1), https://arxiv.org/abs/2507.04573v1,
   DOI: https://doi.org/10.4134/CKMS.c240263. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Support.WeaklyLaskerian

import PaperLib.RingTheory.Support.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Inductive Ascending Chain Construction for Weakly Laskerian Modules

Formalization of the contradiction construction and intermediate lemmas from Section 2 of
Ali Fathi, *A new characterization of the weakly Laskerian (FSF) modules* (`arXiv:2507.04573v1`,
Communications of the Korean Mathematical Society, 2025), establishing `(i) ⇒ (ii)` of the main
equivalence.

Under the assumption that no finitely generated submodule $K \le M$ satisfies
$\mathrm{Supp}_R(M / K) = \mathrm{Ass}_R(M / K)$, we inductively construct an ascending chain
of finitely generated submodules $0 = M_0 \le M_1 \le \dots$ together with maximal prime ideals
$\mathfrak{p}_{n+1} \in \mathrm{Supp}_R(M / M_n) \setminus \mathrm{Ass}_R(M / M_n)$, associated
primes $\mathfrak{q}_{n+1} < \mathfrak{p}_{n+1}$ in $\mathrm{Ass}_R(M / M_n)$, and witness
elements $x_{n+1} \in M$ with $(M_n :_R \{x_{n+1}\}) = \mathfrak{q}_{n+1}$. Passing to the union
$M_\infty = \bigsqcup_n M_n$ yields an infinite family of pairwise distinct associated primes
$\mathfrak{p}_1, \mathfrak{p}_2, \dots \in \mathrm{Ass}_R(M / M_\infty)$, contradicting the
weakly Laskerian hypothesis.

## Main declarations

- `Papers.arxiv_2507_04573.associatedPrimes_quotient_sup_ideal_smul_eq_singleton`:
  single-step associated-prime calculation for $(K + \mathfrak{p} x) / K$.
- `Papers.arxiv_2507_04573.seqSubmodule`, `Papers.arxiv_2507_04573.seqMaxPrime`,
  `Papers.arxiv_2507_04573.seqAssPrime`, `Papers.arxiv_2507_04573.seqElem`,
  `Papers.arxiv_2507_04573.limitSubmodule`,
  `Papers.arxiv_2507_04573.seqSubmodule_strictMono`,
  `Papers.arxiv_2507_04573.coe_limitSubmodule`: the inductive chain sequences and limit union
  (with 0-based index `n` corresponding to index `n + 1` in the source for primes and elements),
  along with their specification theorems.
- `Papers.arxiv_2507_04573.lemma_one`: $\mathrm{Ass}_R(M_{j+1} / M_j) = \{\mathfrak{q}_{j+1}\}$.
- `Papers.arxiv_2507_04573.lemma_two`: $\mathfrak{p}_{i+1} = (M_{j+1} :_R \{x_{i+1}\}) \in
  \mathrm{Ass}_R(M / M_{j+1})$ for $i \le j$ and $\mathfrak{p}_{i+1} \not\le \mathfrak{p}_{j+1}$
  for $i < j$.
- `Papers.arxiv_2507_04573.limitSubmodule_colon_eq`:
  $(M_\infty :_R \{x_{i+1}\}) = \mathfrak{p}_{i+1}$.
- `Papers.arxiv_2507_04573.exists_fg_support_eq_associatedPrimeSpectrum_of_isWeaklyLaskerian`:
  if $M$ is weakly Laskerian over a commutative Noetherian ring $R$, then there exists a finitely
  generated submodule $N \le M$ with $\mathrm{Supp}_R(M / N) = \mathrm{Ass}_R(M / N)$ and
  $\mathrm{Supp}_R(M / N)$ finite.

## Source correspondence

- `FSF-new.tex`:
  - Section 2 (`\label{lem1}`, `FSF-new.tex:130-131`):
    `Papers.arxiv_2507_04573.associatedPrimes_quotient_sup_ideal_smul_eq_singleton`,
    `Papers.arxiv_2507_04573.lemma_one`.
  - Section 2 (unnumbered lemma, `FSF-new.tex:137-138`):
    `Papers.arxiv_2507_04573.lemma_two`.
  - Section 2 (`(i) ⇒ (ii)` of Main Theorem, `FSF-new.tex:125-151`):
    `Papers.arxiv_2507_04573.seqSubmodule`, `Papers.arxiv_2507_04573.seqMaxPrime`,
    `Papers.arxiv_2507_04573.seqAssPrime`, `Papers.arxiv_2507_04573.seqElem`,
    `Papers.arxiv_2507_04573.limitSubmodule`,
    `Papers.arxiv_2507_04573.seqSubmodule_strictMono`,
    `Papers.arxiv_2507_04573.coe_limitSubmodule`,
    `Papers.arxiv_2507_04573.limitSubmodule_colon_eq`,
    `Papers.arxiv_2507_04573.exists_fg_support_eq_associatedPrimeSpectrum_of_isWeaklyLaskerian`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_04573

section ColonHelpers

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma bot_colon_mkQ_eq (K : Submodule R M) (x : M) :
    (⊥ : Submodule R (M ⧸ K)).colon {K.mkQ x} = K.colon {x} := by
  ext r
  simp only [Submodule.mem_colon_singleton, Submodule.mem_bot, Submodule.mkQ_apply,
    ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]

end ColonHelpers

section InductiveConstruction

variable {R M : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]

private lemma mem_associatedPrimes_quotient_iff (K : Submodule R M) (I : Ideal R) :
    I ∈ associatedPrimes R (M ⧸ K) ↔ I.IsPrime ∧ ∃ x : M, I = K.colon {x} := by
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := K.mkQ_surjective y
    exact ⟨x, bot_colon_mkQ_eq K x⟩
  · rintro ⟨x, rfl⟩
    exact ⟨K.mkQ x, (bot_colon_mkQ_eq K x).symm⟩

private lemma exists_prime_step (K : Submodule R M)
    (hne : Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) :
    ∃ (p q : Ideal R) (x : M),
      ∃ (hp : p.IsPrime),
        (⟨p, hp⟩ : PrimeSpectrum R) ∈ Module.support R (M ⧸ K) ∧
        p ∉ associatedPrimes R (M ⧸ K) ∧
        (∀ I : Ideal R, (hI : I.IsPrime) →
          (⟨I, hI⟩ : PrimeSpectrum R) ∈ Module.support R (M ⧸ K) →
          I ∉ associatedPrimes R (M ⧸ K) → ¬ p < I) ∧
        q ∈ associatedPrimes R (M ⧸ K) ∧
        q < p ∧
        q = K.colon {x} := by
  have hdiff : (Module.support R (M ⧸ K) \ Module.associatedPrimeSpectrum R (M ⧸ K)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact hne (Set.Subset.antisymm hempty Module.associatedPrimeSpectrum_subset_support)
  let primeDiff : Set (Ideal R) :=
    {I : Ideal R | ∃ hI : I.IsPrime,
      (⟨I, hI⟩ : PrimeSpectrum R) ∈ Module.support R (M ⧸ K) ∧
        I ∉ associatedPrimes R (M ⧸ K)}
  have hDiff_ne : primeDiff.Nonempty := by
    obtain ⟨r, hr_supp, hr_not_ass⟩ := hdiff
    exact ⟨r.asIdeal, r.isPrime, hr_supp, hr_not_ass⟩
  obtain ⟨p, ⟨hp_prime, hp_supp, hp_not_ass⟩, hp_max⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R) primeDiff hDiff_ne
  obtain ⟨q, hq_ass, hq_le⟩ :=
    Module.mem_support_iff_exists_associatedPrimes_le.mp hp_supp
  have hq_ne : q ≠ p := fun heq ↦ hp_not_ass (heq ▸ hq_ass)
  have hq_lt : q < p := lt_of_le_of_ne hq_le hq_ne
  obtain ⟨_, x, hq_eq⟩ := (mem_associatedPrimes_quotient_iff K q).mp hq_ass
  refine ⟨p, q, x, hp_prime, hp_supp, hp_not_ass, fun I hI hIsupp hInot ↦ ?_, hq_ass, hq_lt, hq_eq⟩
  exact hp_max I ⟨hI, hIsupp, hInot⟩

/-- Unconditional single-step associated-prime calculation: if $q = (K :_R \{x\})$ is prime and
$p \not\le q$, then for $M' = K + p x$ one has $\mathrm{Ass}_R(M' / K) = \{q\}$. -/
theorem associatedPrimes_quotient_sup_ideal_smul_eq_singleton (K : Submodule R M)
    {p q : Ideal R} {x : M} (hq_prime : q.IsPrime) (hq_eq : q = K.colon {x})
    (hp_not_le : ¬ p ≤ q) :
    associatedPrimes R
        ((K ⊔ Submodule.map (LinearMap.toSpanSingleton R M x) p).map K.mkQ) = {q} := by
  let M' : Submodule R M := K ⊔ Submodule.map (LinearMap.toSpanSingleton R M x) p
  obtain ⟨b, hbp, hbq⟩ := IsConcreteLE.not_le_iff_exists.mp hp_not_le
  have hbx_mem : b • x ∈ M' :=
    Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨b, hbp, rfl⟩)
  have hbx_not_K : b • x ∉ K := fun hmem ↦
    hbq (hq_eq ▸ Submodule.mem_colon_singleton.mpr hmem)
  have hne0 : (⟨K.mkQ (b • x), Submodule.mem_map_of_mem hbx_mem⟩ : M'.map K.mkQ) ≠ 0 := by
    intro hzero
    apply hbx_not_K
    rw [← Submodule.Quotient.mk_eq_zero]
    exact congrArg Subtype.val hzero
  have : Nontrivial (M'.map K.mkQ) := ⟨⟨⟨K.mkQ (b • x), Submodule.mem_map_of_mem hbx_mem⟩, 0, hne0⟩⟩
  obtain ⟨r₀, hr₀⟩ := associatedPrimes.nonempty R (M'.map K.mkQ)
  have hsub : ∀ r ∈ associatedPrimes R (M'.map K.mkQ), r = q := by
    intro r hr
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hr
    obtain ⟨hr_prime, ⟨y, hy⟩, hr_eq⟩ := hr
    obtain ⟨m, hm, hmy⟩ := Submodule.mem_map.mp hy
    rcases Submodule.mem_sup.mp hm with ⟨k, hk, z, hz, rfl⟩
    obtain ⟨a, ha, hza⟩ := Submodule.mem_map.mp hz
    rw [LinearMap.toSpanSingleton_apply] at hza
    rw [← hza] at hmy
    have hmkQ : K.mkQ (k + a • x) = K.mkQ (a • x) := by
      rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr hk, zero_add]
    have ha_not_q : a ∉ q := by
      intro haq
      apply hr_prime.ne_top
      rw [hr_eq, Submodule.colon_eq_top_iff_subset, Set.singleton_subset_iff]
      apply Subtype.ext
      change y = 0
      rw [← hmy, hmkQ]
      exact (Submodule.Quotient.mk_eq_zero K).mpr
        (Submodule.mem_colon_singleton.mp (hq_eq ▸ haq))
    apply le_antisymm
    · intro c hcr
      have hcy : c • (⟨y, hy⟩ : M'.map K.mkQ) = 0 :=
        Submodule.mem_colon_singleton.mp (hr_eq ▸ hcr)
      have hca : c • (a • x) ∈ K := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_smul, ← hmkQ, hmy]
        exact congrArg Subtype.val hcy
      rw [← mul_smul] at hca
      have hprod : c * a ∈ q := hq_eq ▸ Submodule.mem_colon_singleton.mpr hca
      exact (hq_prime.mem_or_mem hprod).resolve_right ha_not_q
    · intro c hcq
      rw [hr_eq, Submodule.mem_colon_singleton]
      apply Subtype.ext
      change c • y = 0
      rw [← hmy, hmkQ, ← map_smul, smul_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact K.smul_mem a (Submodule.mem_colon_singleton.mp (hq_eq ▸ hcq))
  ext r
  rw [Set.mem_singleton_iff]
  exact ⟨hsub r, fun h ↦ h ▸ (hsub r₀ hr₀ ▸ hr₀)⟩

variable (R M)

private noncomputable def seqAux
    (hnot : ∀ K : Submodule R M, K.FG →
      Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) :
    ℕ → {K : Submodule R M // K.FG}
  | 0 => ⟨⊥, Submodule.fg_bot⟩
  | n + 1 =>
    let K := (seqAux hnot n).1
    let hK := (seqAux hnot n).2
    let hex := exists_prime_step K (hnot K hK)
    let p := hex.choose
    let x := hex.choose_spec.choose_spec.choose
    ⟨K ⊔ Submodule.map (LinearMap.toSpanSingleton R M x) p,
      hK.sup ((IsNoetherian.noetherian p).map _)⟩

/-- The $n$-th finitely generated submodule $M_n \le M$ in the ascending chain ($M_0 = 0$). -/
noncomputable def seqSubmodule
    (hnot : ∀ K : Submodule R M, K.FG →
      Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) (n : ℕ) :
    Submodule R M :=
  (seqAux R M hnot n).1

/-- The maximal prime $\mathfrak{p}_{n+1} \in \mathrm{Supp}_R(M / M_n) \setminus
\mathrm{Ass}_R(M / M_n)$ chosen at step $n$. -/
noncomputable def seqMaxPrime
    (hnot : ∀ K : Submodule R M, K.FG →
      Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) (n : ℕ) :
    Ideal R :=
  (exists_prime_step (seqSubmodule R M hnot n) (hnot _ (seqAux R M hnot n).2)).choose

/-- The associated prime $\mathfrak{q}_{n+1} \in \mathrm{Ass}_R(M / M_n)$ with
$\mathfrak{q}_{n+1} < \mathfrak{p}_{n+1}$ chosen at step $n$. -/
noncomputable def seqAssPrime
    (hnot : ∀ K : Submodule R M, K.FG →
      Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) (n : ℕ) :
    Ideal R :=
  (exists_prime_step (seqSubmodule R M hnot n) (hnot _ (seqAux R M hnot n).2)).choose_spec.choose

/-- The witness element $x_{n+1} \in M$ satisfying $(M_n :_R \{x_{n+1}\}) = \mathfrak{q}_{n+1}$. -/
noncomputable def seqElem
    (hnot : ∀ K : Submodule R M, K.FG →
      Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) (n : ℕ) :
    M :=
  (exists_prime_step (seqSubmodule R M hnot n)
    (hnot _ (seqAux R M hnot n).2)).choose_spec.choose_spec.choose

/-- Limit union submodule $M_\infty := \bigcup_{n=0}^\infty M_n = \bigsqcup_{n \in \mathbb{N}} M_n$
used in the final contradiction step. -/
noncomputable def limitSubmodule
    (hnot : ∀ K : Submodule R M, K.FG →
      Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) :
    Submodule R M :=
  ⨆ n : ℕ, seqSubmodule R M hnot n

variable {R M}

/-- The initial submodule $M_0$ in the ascending chain is $\bot$. -/
@[simp]
theorem seqSubmodule_zero (hnot : ∀ K : Submodule R M, K.FG →
    Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) :
    seqSubmodule R M hnot 0 = ⊥ := by
  rfl

/-- Every submodule $M_n$ in the ascending chain is finitely generated. -/
theorem seqSubmodule_fg (hnot : ∀ K : Submodule R M, K.FG →
    Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) (n : ℕ) :
    (seqSubmodule R M hnot n).FG :=
  (seqAux R M hnot n).2

/-- Recursive step $M_{n+1} = M_n + \mathfrak{p}_{n+1} x_{n+1}$ of the ascending chain. -/
theorem seqSubmodule_succ (hnot : ∀ K : Submodule R M, K.FG →
    Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) (n : ℕ) :
    seqSubmodule R M hnot (n + 1) =
      seqSubmodule R M hnot n ⊔
        Submodule.map (LinearMap.toSpanSingleton R M (seqElem R M hnot n))
          (seqMaxPrime R M hnot n) := by
  rfl

/-- The sequence $n \mapsto M_n$ is monotone increasing. -/
theorem seqSubmodule_monotone (hnot : ∀ K : Submodule R M, K.FG →
    Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) :
    Monotone (seqSubmodule R M hnot) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [seqSubmodule_succ]
    exact le_sup_left

/-- Definitional characterization of `limitSubmodule` as $\bigsqcup_{n \in \mathbb{N}} M_n$. -/
theorem limitSubmodule_def (hnot : ∀ K : Submodule R M, K.FG →
    Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) :
    limitSubmodule R M hnot = ⨆ n : ℕ, seqSubmodule R M hnot n := by
  rfl

/-- Each chosen ideal $\mathfrak{p}_{n+1}$ is prime. -/
theorem seqMaxPrime_isPrime (hnot : ∀ K : Submodule R M, K.FG →
    Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) (n : ℕ) :
    (seqMaxPrime R M hnot n).IsPrime :=
  (exists_prime_step _ (hnot _ (seqSubmodule_fg hnot n))).choose_spec.choose_spec.choose_spec.1

/-- Each chosen prime $\mathfrak{p}_{n+1}$ lies in $\mathrm{Supp}_R(M / M_n)$. -/
theorem seqMaxPrime_mem_support (hnot : ∀ K : Submodule R M, K.FG →
    Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) (n : ℕ) :
    (⟨seqMaxPrime R M hnot n, seqMaxPrime_isPrime hnot n⟩ : PrimeSpectrum R) ∈
      Module.support R (M ⧸ seqSubmodule R M hnot n) :=
  (exists_prime_step _ (hnot _ (seqSubmodule_fg hnot n))).choose_spec.choose_spec.choose_spec.2.1

/-- Each chosen prime $\mathfrak{p}_{n+1}$ does not lie in $\mathrm{Ass}_R(M / M_n)$. -/
theorem seqMaxPrime_notMem_associatedPrimes (hnot : ∀ K : Submodule R M, K.FG →
    Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) (n : ℕ) :
    seqMaxPrime R M hnot n ∉ associatedPrimes R (M ⧸ seqSubmodule R M hnot n) :=
  (exists_prime_step _ (hnot _ (seqSubmodule_fg hnot n))).choose_spec.choose_spec.choose_spec.2.2.1

/-- Maximality of $\mathfrak{p}_{n+1}$ in
$\mathrm{Supp}_R(M / M_n) \setminus \mathrm{Ass}_R(M / M_n)$. -/
theorem seqMaxPrime_maximal (hnot : ∀ K : Submodule R M, K.FG →
    Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) (n : ℕ)
    {I : Ideal R} (hI : I.IsPrime)
    (hIsupp : (⟨I, hI⟩ : PrimeSpectrum R) ∈ Module.support R (M ⧸ seqSubmodule R M hnot n))
    (hInot : I ∉ associatedPrimes R (M ⧸ seqSubmodule R M hnot n)) :
    ¬ seqMaxPrime R M hnot n < I :=
  (exists_prime_step _
    (hnot _ (seqSubmodule_fg hnot n))).choose_spec.choose_spec.choose_spec.2.2.2.1
    I hI hIsupp hInot

/-- Each chosen ideal $\mathfrak{q}_{n+1}$ belongs to $\mathrm{Ass}_R(M / M_n)$. -/
theorem seqAssPrime_mem_associatedPrimes (hnot : ∀ K : Submodule R M, K.FG →
    Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) (n : ℕ) :
    seqAssPrime R M hnot n ∈ associatedPrimes R (M ⧸ seqSubmodule R M hnot n) :=
  (exists_prime_step _
    (hnot _ (seqSubmodule_fg hnot n))).choose_spec.choose_spec.choose_spec.2.2.2.2.1

/-- Each chosen ideal $\mathfrak{q}_{n+1}$ is prime. -/
theorem seqAssPrime_isPrime (hnot : ∀ K : Submodule R M, K.FG →
    Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) (n : ℕ) :
    (seqAssPrime R M hnot n).IsPrime :=
  (seqAssPrime_mem_associatedPrimes hnot n).isPrime

/-- Strict containment $\mathfrak{q}_{n+1} < \mathfrak{p}_{n+1}$ at step $n$. -/
theorem seqAssPrime_lt_seqMaxPrime (hnot : ∀ K : Submodule R M, K.FG →
    Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) (n : ℕ) :
    seqAssPrime R M hnot n < seqMaxPrime R M hnot n :=
  (exists_prime_step _
    (hnot _ (seqSubmodule_fg hnot n))).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1

/-- Colon identity $\mathfrak{q}_{n+1} = (M_n :_R \{x_{n+1}\})$ at step $n$. -/
theorem seqAssPrime_eq_colon (hnot : ∀ K : Submodule R M, K.FG →
    Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) (n : ℕ) :
    seqAssPrime R M hnot n = (seqSubmodule R M hnot n).colon {seqElem R M hnot n} :=
  (exists_prime_step _
    (hnot _ (seqSubmodule_fg hnot n))).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2

/-- The ascending chain $M_0 < M_1 < M_2 < \dots$ is strictly increasing because
$\mathfrak{p}_{n+1} \not\subseteq \mathfrak{q}_{n+1}$ at every step. -/
theorem seqSubmodule_strictMono (hnot : ∀ K : Submodule R M, K.FG →
    Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) :
    StrictMono (seqSubmodule R M hnot) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    have hnot_le : ¬ seqMaxPrime R M hnot n ≤ seqAssPrime R M hnot n :=
      not_le_of_gt (seqAssPrime_lt_seqMaxPrime hnot n)
    obtain ⟨b, hbp, hbq⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
    refine lt_of_le_of_ne (seqSubmodule_monotone hnot (Nat.le_succ n)) fun heq ↦ hbq ?_
    rw [seqAssPrime_eq_colon hnot n, Submodule.mem_colon_singleton, heq, seqSubmodule_succ]
    exact Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨b, hbp, rfl⟩)

/-- The underlying carrier set of `limitSubmodule` coincides with the 1-indexed set-theoretic union
$\bigcup_{n=0}^\infty M_{n+1} = \bigcup_{i=1}^\infty M_i$. -/
theorem coe_limitSubmodule (hnot : ∀ K : Submodule R M, K.FG →
    Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) :
    (limitSubmodule R M hnot : Set M) =
      ⋃ n : ℕ, (seqSubmodule R M hnot (n + 1) : Set M) := by
  ext x
  rw [SetLike.mem_coe, limitSubmodule_def, Submodule.mem_iSup_of_directed
    (seqSubmodule R M hnot) (seqSubmodule_monotone hnot).directed_le, Set.mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, seqSubmodule_monotone hnot (Nat.le_succ k) hk⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, hn⟩

/-- For each step $j \in \mathbb{N}$ in the ascending chain,
$\mathrm{Ass}_R(M_{j+1} / M_j) = \{\mathfrak{q}_{j+1}\}$, stated both for the quotient image
inside $M / M_j$ and for the intrinsic quotient $M_{j+1} / (M_j \cap M_{j+1})$. -/
theorem lemma_one (hnot : ∀ K : Submodule R M, K.FG →
    Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) (j : ℕ) :
    associatedPrimes R ((seqSubmodule R M hnot (j + 1)).map (seqSubmodule R M hnot j).mkQ) =
        {seqAssPrime R M hnot j} ∧
      associatedPrimes R
          (↥(seqSubmodule R M hnot (j + 1)) ⧸
            (seqSubmodule R M hnot j).submoduleOf (seqSubmodule R M hnot (j + 1))) =
        {seqAssPrime R M hnot j} := by
  have hnot_le : ¬ seqMaxPrime R M hnot j ≤ seqAssPrime R M hnot j :=
    not_le_of_gt (seqAssPrime_lt_seqMaxPrime hnot j)
  have hmain : associatedPrimes R
      ((seqSubmodule R M hnot (j + 1)).map (seqSubmodule R M hnot j).mkQ) =
      {seqAssPrime R M hnot j} := by
    rw [seqSubmodule_succ]
    exact associatedPrimes_quotient_sup_ideal_smul_eq_singleton (seqSubmodule R M hnot j)
      (seqAssPrime_isPrime hnot j) (seqAssPrime_eq_colon hnot j) hnot_le
  refine ⟨hmain, ?_⟩
  let Mj := seqSubmodule R M hnot j
  let Mj1 := seqSubmodule R M hnot (j + 1)
  let φ := Mj.mkQ.comp Mj1.subtype
  have hker : LinearMap.ker φ = Mj.submoduleOf Mj1 := by
    ext ⟨x, hx⟩
    simp [φ, Submodule.submoduleOf, Submodule.Quotient.mk_eq_zero]
  have hrange : LinearMap.range φ = Mj1.map Mj.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  let e : (↥Mj1 ⧸ Mj.submoduleOf Mj1) ≃ₗ[R] (Mj1.map Mj.mkQ) :=
    (Submodule.quotEquivOfEq (Mj.submoduleOf Mj1) (LinearMap.ker φ) hker.symm).trans
      ((LinearMap.quotKerEquivRange φ).trans (LinearEquiv.ofEq _ _ hrange))
  rw [LinearEquiv.AssociatedPrimes.eq e]
  exact hmain

private lemma lemma_two_diag (hnot : ∀ K : Submodule R M, K.FG →
    Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) (j : ℕ) :
    seqMaxPrime R M hnot j = (seqSubmodule R M hnot (j + 1)).colon {seqElem R M hnot j} ∧
      seqMaxPrime R M hnot j ∈ associatedPrimes R (M ⧸ seqSubmodule R M hnot (j + 1)) := by
  have heq : seqMaxPrime R M hnot j =
      (seqSubmodule R M hnot (j + 1)).colon {seqElem R M hnot j} := by
    apply le_antisymm
    · intro r hr
      rw [Submodule.mem_colon_singleton, seqSubmodule_succ]
      exact Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨r, hr, rfl⟩)
    · intro r hr
      rw [Submodule.mem_colon_singleton, seqSubmodule_succ, Submodule.mem_sup] at hr
      rcases hr with ⟨m, hm, z, hz, hsum⟩
      obtain ⟨a, ha, hza⟩ := Submodule.mem_map.mp hz
      rw [LinearMap.toSpanSingleton_apply] at hza
      rw [← hza] at hsum
      have hsub : (r - a) • seqElem R M hnot j ∈ seqSubmodule R M hnot j := by
        rw [sub_smul, ← hsum, add_sub_cancel_right]
        exact hm
      have hdiff : r - a ∈ seqAssPrime R M hnot j := by
        rw [seqAssPrime_eq_colon hnot j, Submodule.mem_colon_singleton]
        exact hsub
      have hle : seqAssPrime R M hnot j ≤ seqMaxPrime R M hnot j :=
        (seqAssPrime_lt_seqMaxPrime hnot j).le
      simpa using (seqMaxPrime R M hnot j).add_mem (hle hdiff) ha
  refine ⟨heq, (mem_associatedPrimes_quotient_iff _ _).mpr ?_⟩
  exact ⟨seqMaxPrime_isPrime hnot j, seqElem R M hnot j, heq⟩

private lemma lemma_two_not_le (hnot : ∀ K : Submodule R M, K.FG →
    Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) :
    ∀ {i j : ℕ}, i < j → ¬ seqMaxPrime R M hnot i ≤ seqMaxPrime R M hnot j := by
  classical
  by_contra hbad
  push Not at hbad
  have hex : ∃ j : ℕ, ∃ i < j, seqMaxPrime R M hnot i ≤ seqMaxPrime R M hnot j := by
    obtain ⟨i, j, hij, hle⟩ := hbad
    exact ⟨j, i, hij, hle⟩
  let j := Nat.find hex
  obtain ⟨i, hij, hle⟩ := Nat.find_spec hex
  have hnot_ass_j : seqMaxPrime R M hnot j ∉ associatedPrimes R (M ⧸ seqSubmodule R M hnot j) :=
    seqMaxPrime_notMem_associatedPrimes hnot j
  have hs : ∃ s : ℕ, i ≤ s ∧ s < j ∧
      seqMaxPrime R M hnot j ∈ associatedPrimes R (M ⧸ seqSubmodule R M hnot s) := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hi1_mem : seqMaxPrime R M hnot j ∈
          associatedPrimes R (M ⧸ seqSubmodule R M hnot (i + 1)) := by
        rw [← heq]
        exact (lemma_two_diag hnot i).2
      have hi1_ne : i + 1 ≠ j := fun heq_idx ↦
        hnot_ass_j (heq_idx ▸ hi1_mem)
      exact ⟨i + 1, Nat.le_succ i, lt_of_le_of_ne hij hi1_ne, hi1_mem⟩
    · have hsupp_j : (⟨seqMaxPrime R M hnot j, seqMaxPrime_isPrime hnot j⟩ : PrimeSpectrum R) ∈
          Module.support R (M ⧸ seqSubmodule R M hnot i) :=
        Module.mem_support_mono hlt.le (seqMaxPrime_mem_support hnot i)
      have hj_ass_i : seqMaxPrime R M hnot j ∈
          associatedPrimes R (M ⧸ seqSubmodule R M hnot i) := by
        by_contra hnot_in
        exact seqMaxPrime_maximal hnot i (seqMaxPrime_isPrime hnot j) hsupp_j hnot_in hlt
      exact ⟨i, le_rfl, hij, hj_ass_i⟩
  obtain ⟨s, his, hsj, hs_mem⟩ := hs
  have hset : ∃ t : ℕ, s ≤ t ∧
      seqMaxPrime R M hnot j ∉ associatedPrimes R (M ⧸ seqSubmodule R M hnot t) :=
    ⟨j, hsj.le, hnot_ass_j⟩
  obtain ⟨hst, ht_not⟩ := Nat.find_spec hset
  have ht_pos : 0 < Nat.find hset := by
    by_contra h0
    have ht0 : Nat.find hset = 0 := Nat.eq_zero_of_not_pos h0
    have hs0 : s = 0 := Nat.eq_zero_of_le_zero (ht0 ▸ hst)
    rw [ht0] at ht_not
    rw [hs0] at hs_mem
    exact ht_not hs_mem
  obtain ⟨k, htk⟩ : ∃ k, Nat.find hset = k + 1 := Nat.exists_eq_succ_of_ne_zero ht_pos.ne'
  have hk_lt_t : k < Nat.find hset := htk ▸ Nat.lt_succ_self k
  have hsk : s ≤ k := by
    by_contra hlt_sk
    have hks : k < s := Nat.lt_of_not_ge hlt_sk
    have hteq : Nat.find hset = s := le_antisymm (htk ▸ Nat.succ_le_of_lt hks) hst
    rw [hteq] at ht_not
    exact ht_not hs_mem
  have hk_ass : seqMaxPrime R M hnot j ∈ associatedPrimes R (M ⧸ seqSubmodule R M hnot k) := by
    by_contra hkn
    exact Nat.find_min hset hk_lt_t ⟨hsk, hkn⟩
  have hle_t : Nat.find hset ≤ j := Nat.find_min' hset ⟨hsj.le, hnot_ass_j⟩
  rw [htk] at hle_t
  have hkj : k < j := Nat.lt_of_succ_le hle_t
  let K := (seqSubmodule R M hnot (k + 1)).map (seqSubmodule R M hnot k).mkQ
  have hmono_k := seqSubmodule_monotone hnot (Nat.le_succ k)
  let eQ : ((M ⧸ seqSubmodule R M hnot k) ⧸ K) ≃ₗ[R]
      (M ⧸ seqSubmodule R M hnot (k + 1)) :=
    Submodule.quotientQuotientEquivQuotient (seqSubmodule R M hnot k)
      (seqSubmodule R M hnot (k + 1)) hmono_k
  have hex_k := associatedPrimes.subset_union_of_exact K.injective_subtype
    (LinearMap.exact_subtype_mkQ K)
  rw [LinearEquiv.AssociatedPrimes.eq eQ] at hex_k
  have hmem_union := hex_k hk_ass
  have ht_not' : seqMaxPrime R M hnot j ∉
      associatedPrimes R (M ⧸ seqSubmodule R M hnot (k + 1)) := htk ▸ ht_not
  have hmem_K : seqMaxPrime R M hnot j ∈ associatedPrimes R K :=
    hmem_union.resolve_right ht_not'
  rw [(lemma_one hnot k).1, Set.mem_singleton_iff] at hmem_K
  have hpi_lt_pk : seqMaxPrime R M hnot i < seqMaxPrime R M hnot k :=
    lt_of_le_of_lt hle (hmem_K ▸ seqAssPrime_lt_seqMaxPrime hnot k)
  have hik : i < k := by
    have hik_le : i ≤ k := le_trans his hsk
    exact lt_of_le_of_ne hik_le fun heq ↦ ne_of_lt hpi_lt_pk (congrArg _ heq)
  exact Nat.find_min hex hkj ⟨i, hik, hpi_lt_pk.le⟩

/-- For all $i \le j$, $\mathfrak{p}_{i+1} = (M_{j+1} :_R \{x_{i+1}\}) \in
\mathrm{Ass}_R(M / M_{j+1})$, and for all $i < j$,
$\mathfrak{p}_{i+1} \not\subseteq \mathfrak{p}_{j+1}$. -/
theorem lemma_two (hnot : ∀ K : Submodule R M, K.FG →
    Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) :
    (∀ ⦃i j : ℕ⦄, i ≤ j →
      seqMaxPrime R M hnot i = (seqSubmodule R M hnot (j + 1)).colon {seqElem R M hnot i} ∧
        seqMaxPrime R M hnot i ∈ associatedPrimes R (M ⧸ seqSubmodule R M hnot (j + 1))) ∧
    (∀ ⦃i j : ℕ⦄, i < j → ¬ seqMaxPrime R M hnot i ≤ seqMaxPrime R M hnot j) := by
  refine ⟨fun {i j} hij ↦ ?_, fun {i j} hij ↦ lemma_two_not_le hnot hij⟩
  have heq : ∀ j : ℕ, ∀ i ≤ j,
      seqMaxPrime R M hnot i = (seqSubmodule R M hnot (j + 1)).colon {seqElem R M hnot i} := by
    intro j
    induction j with
    | zero =>
      intro i hi
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      exact (lemma_two_diag hnot 0).1
    | succ j ih =>
      intro i hi
      rcases eq_or_lt_of_le hi with rfl | hij'
      · exact (lemma_two_diag hnot (j + 1)).1
      · have hij_le : i ≤ j := Nat.lt_succ_iff.mp hij'
        have hih := ih i hij_le
        have hnot_le : ¬ seqMaxPrime R M hnot i ≤ seqMaxPrime R M hnot (j + 1) :=
          lemma_two_not_le hnot hij'
        obtain ⟨s, hsi, hsj1⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
        apply le_antisymm
        · exact hih.le.trans (Submodule.colon_mono
            (seqSubmodule_monotone hnot (Nat.le_succ (j + 1))) Set.Subset.rfl)
        · intro r hr
          rw [Submodule.mem_colon_singleton, seqSubmodule_succ, Submodule.mem_sup] at hr
          rcases hr with ⟨m, hm, z, hz, hsum⟩
          obtain ⟨a, ha, hza⟩ := Submodule.mem_map.mp hz
          rw [LinearMap.toSpanSingleton_apply] at hza
          rw [← hza] at hsum
          have hsx_mem : s • seqElem R M hnot i ∈ seqSubmodule R M hnot (j + 1) := by
            rw [← Submodule.mem_colon_singleton, ← hih]
            exact hsi
          have hsrx_mem : (s * r) • seqElem R M hnot i ∈ seqSubmodule R M hnot (j + 1) := by
            rw [mul_comm, mul_smul]
            exact (seqSubmodule R M hnot (j + 1)).smul_mem r hsx_mem
          have hsax_mem : (s * a) • seqElem R M hnot (j + 1) ∈ seqSubmodule R M hnot (j + 1) := by
            have heq_mul : (s * a) • seqElem R M hnot (j + 1) =
                (s * r) • seqElem R M hnot i - s • m := by
              rw [mul_smul, eq_sub_of_add_eq' hsum, smul_sub, mul_smul]
            rw [heq_mul]
            exact (seqSubmodule R M hnot (j + 1)).sub_mem hsrx_mem
              ((seqSubmodule R M hnot (j + 1)).smul_mem s hm)
          have hsa_q : s * a ∈ seqAssPrime R M hnot (j + 1) := by
            rw [seqAssPrime_eq_colon hnot (j + 1), Submodule.mem_colon_singleton]
            exact hsax_mem
          have hs_not_q : s ∉ seqAssPrime R M hnot (j + 1) := fun hmem ↦
            hsj1 ((seqAssPrime_lt_seqMaxPrime hnot (j + 1)).le hmem)
          have ha_q : a ∈ seqAssPrime R M hnot (j + 1) :=
            ((seqAssPrime_isPrime hnot (j + 1)).mem_or_mem hsa_q).resolve_left hs_not_q
          have hax_mem : a • seqElem R M hnot (j + 1) ∈ seqSubmodule R M hnot (j + 1) := by
            rw [← Submodule.mem_colon_singleton, ← seqAssPrime_eq_colon hnot (j + 1)]
            exact ha_q
          have hrx_mem : r • seqElem R M hnot i ∈ seqSubmodule R M hnot (j + 1) := by
            rw [← hsum]
            exact (seqSubmodule R M hnot (j + 1)).add_mem hm hax_mem
          rw [hih, Submodule.mem_colon_singleton]
          exact hrx_mem
  refine ⟨heq j i hij, (mem_associatedPrimes_quotient_iff _ _).mpr ?_⟩
  exact ⟨seqMaxPrime_isPrime hnot i, seqElem R M hnot i, heq j i hij⟩

/-- For every step $i \in \mathbb{N}$, the colon ideal $(M_\infty :_R \{x_{i+1}\})$ equals
$\mathfrak{p}_{i+1}$. -/
theorem limitSubmodule_colon_eq (hnot : ∀ K : Submodule R M, K.FG →
    Module.support R (M ⧸ K) ≠ Module.associatedPrimeSpectrum R (M ⧸ K)) (i : ℕ) :
    (limitSubmodule R M hnot).colon {seqElem R M hnot i} = seqMaxPrime R M hnot i := by
  apply le_antisymm
  · intro r hr
    rw [Submodule.mem_colon_singleton, limitSubmodule_def] at hr
    obtain ⟨k, hk⟩ := (Submodule.mem_iSup_of_directed (seqSubmodule R M hnot)
      (seqSubmodule_monotone hnot).directed_le).mp hr
    let j := max i k
    have hkj : k ≤ j + 1 := (le_max_right i k).trans (Nat.le_succ j)
    have hrj : r • seqElem R M hnot i ∈ seqSubmodule R M hnot (j + 1) :=
      seqSubmodule_monotone hnot hkj hk
    rw [← Submodule.mem_colon_singleton, ← (lemma_two hnot).1 (le_max_left i k) |>.1] at hrj
    exact hrj
  · intro r hr
    rw [Submodule.mem_colon_singleton, limitSubmodule_def]
    have hle : seqSubmodule R M hnot (i + 1) ≤ ⨆ n : ℕ, seqSubmodule R M hnot n :=
      le_iSup (seqSubmodule R M hnot) (i + 1)
    apply hle
    rw [← Submodule.mem_colon_singleton, ← (lemma_two hnot).1 (le_refl i) |>.1]
    exact hr

/-- If $M$ is weakly Laskerian over a commutative Noetherian ring $R$, then there exists a finitely
generated submodule $N \le M$ with $\mathrm{Supp}_R(M / N) = \mathrm{Ass}_R(M / N)$ and
$\mathrm{Supp}_R(M / N)$ finite. -/
theorem exists_fg_support_eq_associatedPrimeSpectrum_of_isWeaklyLaskerian
    (h : Module.IsWeaklyLaskerian R M) :
    ∃ N : Submodule R M, N.FG ∧
      Module.support R (M ⧸ N) = Module.associatedPrimeSpectrum R (M ⧸ N) ∧
      (Module.support R (M ⧸ N)).Finite := by
  have hex : ∃ N : Submodule R M, N.FG ∧
      Module.support R (M ⧸ N) = Module.associatedPrimeSpectrum R (M ⧸ N) := by
    by_contra hnot
    push Not at hnot
    have hmem : ∀ i : ℕ,
        seqMaxPrime R M hnot i ∈ associatedPrimes R (M ⧸ limitSubmodule R M hnot) := by
      intro i
      rw [mem_associatedPrimes_quotient_iff]
      exact ⟨seqMaxPrime_isPrime hnot i, seqElem R M hnot i, (limitSubmodule_colon_eq hnot i).symm⟩
    have hinj : Function.Injective (seqMaxPrime R M hnot) := by
      intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd hij.le ((lemma_two hnot).2 hlt)
      · rfl
      · exact absurd hij.symm.le ((lemma_two hnot).2 hgt)
    have hinf : (Set.range (seqMaxPrime R M hnot)).Infinite :=
      Set.infinite_range_of_injective hinj
    have hfin := h.finite_associatedPrimes (limitSubmodule R M hnot)
    exact hinf (hfin.subset (Set.range_subset_iff.mpr hmem))
  obtain ⟨N, hNFG, heq⟩ := hex
  refine ⟨N, hNFG, heq, ?_⟩
  rw [heq]
  exact h.finite_associatedPrimeSpectrum N

end InductiveConstruction

end Papers.arxiv_2507_04573
