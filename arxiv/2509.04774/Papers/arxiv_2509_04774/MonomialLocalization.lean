module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Li, Tran Nam Trung, Guangjun Zhu,
   "Associated primes of powers of edge ideals of edge-weighted trees", arXiv:2509.04774v1,
   https://arxiv.org/abs/2509.04774v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes
public import PaperLib.RingTheory.MvPolynomial.WeightedEdgeIdeal
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Monomial Colon Reduction, Disjoint-Support Power Sums, and Asymptotic Associated Primes

Algebraic foundations for the associated primes of powers of monomial ideals in `MvPolynomial V K`,
supporting the analysis of edge ideals of increasing weighted trees in `arXiv:2509.04774`:

1. **Asymptotic stability index and stable associated primes**: `astab I` and `assInfty I` for an
   ideal `I`, together with nonemptiness-guarded specification and minimality lemmas.
2. **Monomial colon power reduction and colon-induced associated-prime inclusion**: dividing `I ^ t`
   (`t ≥ 2`) by a two-variable minimal generator `X x ^ p * X y ^ q` when `y` appears in no other
   minimal generator and `x` appears with degree at least `p` whenever present yields `I ^ (t - 1)`,
   and singleton colon reduction `J₂.colon {u} = J₁` transports `J₁.associatedPrimes` into
   `J₂.associatedPrimes`.
3. **Monomial ideal support and disjoint-support power sums**: `monomialIdealSupport I` is the union
   of variable supports of `MvPolynomial.minimalMonomialExponents I`. For nonzero monomial ideals
   `I, J` with disjoint supports and `t ≥ 1`, `((I ⊔ J) ^ t).associatedPrimes` decomposes into sums
   `p ⊔ q` with `p ∈ (I ^ i).associatedPrimes` and `q ∈ (J ^ (t - i + 1)).associatedPrimes` over
   `1 ≤ i ≤ t`, together with a finite-family induction wrapper for pairwise-disjoint variable
   blocks and an explicit `Fin 3` counterexample showing that the nonzero hypotheses `I ≠ ⊥`,
   `J ≠ ⊥` cannot be omitted.

## Main declarations

- `Papers.arxiv_2509_04774.astab`, `Papers.arxiv_2509_04774.assInfty`,
  `Papers.arxiv_2509_04774.astab_spec`, `Papers.arxiv_2509_04774.astab_le`,
  `Papers.arxiv_2509_04774.associatedPrimes_pow_eq_assInfty_of_ge`
- `Papers.arxiv_2509_04774.colon_pow_monomial_pair_eq_pow_sub_one`,
  `Papers.arxiv_2509_04774.associatedPrimes_subset_of_colon_singleton_eq`
- `Papers.arxiv_2509_04774.monomialIdealSupport`,
  `Papers.arxiv_2509_04774.associatedPrimes_sup_pow`,
  `Papers.arxiv_2509_04774.coordVarIdeal_mem_associatedPrimes_finsetSup_pow_iff`,
  `Papers.arxiv_2509_04774.nonPersistIdeal`,
  `Papers.arxiv_2509_04774.counterexample_associatedPrimes_sup_pow_bot`

## Source correspondence

Formalizes the monomial-ideal preliminaries of `main.tex` in Lean
with standard axioms:
- Introduction (`astab`, `Ass^∞`): `astab`, `assInfty`, `astab_spec`, `astab_le`,
  `associatedPrimes_pow_eq_assInfty_of_ge`.
- `\label{dec-power}` and singleton-colon transport: `colon_pow_monomial_pair_eq_pow_sub_one`,
  `associatedPrimes_subset_of_colon_singleton_eq`.
- `\label{associated-primes}`: `monomialIdealSupport`, `associatedPrimes_sup_pow`,
  `coordVarIdeal_mem_associatedPrimes_finsetSup_pow_iff`.

(Variable-set localization and subtype polynomial extension are formalized in
`Papers.arxiv_2509_04774.VariableLocalization`.)

## Formalization Notes

In `arXiv:2509.04774` (`\label{associated-primes}`, citing `[HQ, Theorem 4.1]`), the
disjoint-support sum-power formula omits the standing hypothesis that `I` and `J` are nonzero
ideals (`I ≠ ⊥` and `J ≠ ⊥`; in `[HQ, Theorem 4.1]` both ideals are assumed nonzero proper). When
`I = ⊥` and `J` is a monomial ideal whose associated primes fail persistence
(`Ass(J) ⊈ Ass(J^2)`), taking `t = 2` and `i = 2` puts `⊥ + P = P` for `P ∈ Ass(J)` on the
right-hand side even when `P ∉ Ass(J^2) = Ass((⊥ + J)^2)`. `nonPersistIdeal` and
`counterexample_associatedPrimes_sup_pow_bot` establish this counterexample over any field `K` in
`MvPolynomial (Fin 3) K`, and `associatedPrimes_sup_pow` proves the sharp statement under `I ≠ ⊥`
and `J ≠ ⊥` (including the `I = ⊤` or `J = ⊤` boundary case, where both sides are empty).
-/

public section

namespace Papers.arxiv_2509_04774

/-! ### 1. Asymptotic stability index and stable associated primes -/

section Astab
variable {R : Type*} [CommSemiring R]

/-- Asymptotic stability index `\mathrm{astab}(I)` of an ideal `I`: the smallest positive integer
`t₀` such that `(I ^ t).associatedPrimes = (I ^ t₀).associatedPrimes` for all `t ≥ t₀`. -/
noncomputable def astab (I : Ideal R) : ℕ :=
  sInf {t₀ : ℕ | 1 ≤ t₀ ∧ ∀ t ≥ t₀, (I ^ t).associatedPrimes = (I ^ t₀).associatedPrimes}

/-- Definitional unfolding of `astab`. -/
theorem astab_def (I : Ideal R) :
    astab I =
      sInf {t₀ : ℕ | 1 ≤ t₀ ∧ ∀ t ≥ t₀, (I ^ t).associatedPrimes = (I ^ t₀).associatedPrimes} := by
  rfl

/-- Asymptotic stable set `\mathrm{Ass}^\infty(I)` of associated primes of high powers of `I`,
defined as `(I ^ astab I).associatedPrimes`. -/
noncomputable def assInfty (I : Ideal R) : Set (Ideal R) :=
  (I ^ astab I).associatedPrimes

/-- Definitional unfolding of `assInfty`. -/
theorem assInfty_def (I : Ideal R) :
    assInfty I = (I ^ astab I).associatedPrimes := by
  rfl

/-- Whenever the stabilization set of `I` is nonempty, `astab I` is positive and stabilizes
`(I ^ t).associatedPrimes` for all `t ≥ astab I`. -/
theorem astab_spec {I : Ideal R}
    (hne : {t₀ : ℕ | 1 ≤ t₀ ∧
      ∀ t ≥ t₀, (I ^ t).associatedPrimes = (I ^ t₀).associatedPrimes}.Nonempty) :
    1 ≤ astab I ∧ ∀ t ≥ astab I, (I ^ t).associatedPrimes = (I ^ astab I).associatedPrimes :=
  Nat.sInf_mem hne

/-- Any positive stabilization threshold `t₀` of `(I ^ t).associatedPrimes` bounds `astab I` from
above. -/
theorem astab_le {I : Ideal R} {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    (hstab : ∀ t ≥ t₀, (I ^ t).associatedPrimes = (I ^ t₀).associatedPrimes) :
    astab I ≤ t₀ :=
  Nat.sInf_le ⟨ht₀, hstab⟩

/-- Whenever `(I ^ t).associatedPrimes` stabilizes at some positive power, every `t ≥ astab I`
satisfies `(I ^ t).associatedPrimes = assInfty I`. -/
theorem associatedPrimes_pow_eq_assInfty_of_ge {I : Ideal R}
    (hne : {t₀ : ℕ | 1 ≤ t₀ ∧
      ∀ t ≥ t₀, (I ^ t).associatedPrimes = (I ^ t₀).associatedPrimes}.Nonempty)
    {t : ℕ} (ht : astab I ≤ t) :
    (I ^ t).associatedPrimes = assInfty I :=
  (astab_spec hne).2 t ht

end Astab

/-! ### 2. Monomial colon power reduction and singleton-colon associated primes -/

section ColonPowerReduction

private lemma X_pow_mul_X_pow_eq_monomial {V K : Type*} [CommSemiring K] (x y : V) (p q : ℕ) :
    (MvPolynomial.X x : MvPolynomial V K) ^ p * MvPolynomial.X y ^ q =
      MvPolynomial.monomial (Finsupp.single x p + Finsupp.single y q) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul]

private lemma finsupp_sum_apply {ι V : Type*} (s : Finset ι) (f : ι → V →₀ ℕ) (v : V) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v :=
  map_sum (Finsupp.lapply v : (V →₀ ℕ) →ₗ[ℕ] ℕ) f s

/-- Dividing `I ^ t` (`t ≥ 2`) by a minimal monomial generator `X x ^ p * X y ^ q` yields
`I ^ (t - 1)` whenever `y` divides no other minimal monomial generator of `I` and every
minimal monomial generator divisible by `X x` has `x`-degree at least `p`. -/
theorem colon_pow_monomial_pair_eq_pow_sub_one {V K : Type*} [CommSemiring K] [Nontrivial K]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) {x y : V} {p q : ℕ}
    (hmem : Finsupp.single x p + Finsupp.single y q ∈ MvPolynomial.minimalMonomialExponents I)
    (hy : ∀ α ∈ MvPolynomial.minimalMonomialExponents I,
      α ≠ Finsupp.single x p + Finsupp.single y q → α y = 0)
    (hx : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, α x ≠ 0 → p ≤ α x)
    {t : ℕ} (ht : 2 ≤ t) :
    (I ^ t).colon ({MvPolynomial.X x ^ p * MvPolynomial.X y ^ q} : Set (MvPolynomial V K)) =
      I ^ (t - 1) := by
  classical
  set γ : V →₀ ℕ := Finsupp.single x p + Finsupp.single y q
  rw [X_pow_mul_X_pow_eq_monomial]
  have hcol_mon : MvPolynomial.IsMonomialIdeal
      ((I ^ t).colon ({MvPolynomial.monomial γ (1 : K)} : Set (MvPolynomial V K))) :=
    (hI.pow t).isMonomialIdeal_colon_singleton_monomial γ
  refine (hcol_mon.ext_iff (hI.pow (t - 1))).mpr fun β ↦ ?_
  rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.monomial_mul_monomial, one_mul]
  constructor
  · intro hβγ
    obtain ⟨f, hf, hfle⟩ :=
      hI.mem_monomialUpperSet_pow_iff.mp (MvPolynomial.mem_monomialUpperSet_iff.mpr hβγ)
    have hmin_ex (j : Fin t) : ∃ α ∈ MvPolynomial.minimalMonomialExponents I, α ≤ f j :=
      MvPolynomial.exists_minimalMonomialExponents_le (hf j)
    choose g hg_min hg_le using hmin_ex
    have hg_sum : ∑ j : Fin t, g j ≤ β + γ := (Finset.sum_le_sum fun j _ ↦ hg_le j).trans hfle
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, t = m + 1 := ⟨t - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    by_cases hex_y : ∃ j : Fin (m + 1), g j y ≠ 0
    · obtain ⟨j₀, hj₀⟩ := hex_y
      have hgj₀_eq : g j₀ = γ := by by_contra hne; exact hj₀ (hy (g j₀) (hg_min j₀) hne)
      rw [← MvPolynomial.mem_monomialUpperSet_iff, hI.mem_monomialUpperSet_pow_iff]
      let g' : Fin m → V →₀ ℕ := fun i ↦ g (j₀.succAbove i)
      refine ⟨g', fun i ↦ (hg_min _).prop, fun v ↦ ?_⟩
      have hv := hg_sum v
      have hsum_v : (∑ j : Fin (m + 1), g j) v = g j₀ v + (∑ i : Fin m, g' i) v := by
        rw [finsupp_sum_apply, finsupp_sum_apply, Fin.sum_univ_succAbove _ j₀]
      rw [hsum_v, hgj₀_eq, Finsupp.add_apply] at hv
      have hv_comm : (∑ i : Fin m, g' i) v + γ v ≤ β v + γ v := by
        have h1 : γ v + (∑ i : Fin m, g' i) v ≤ β v + γ v := hv
        omega
      exact Nat.le_of_add_le_add_right hv_comm
    · push Not at hex_y
      by_cases hex_x : ∃ j : Fin (m + 1), g j x ≠ 0
      · obtain ⟨j₀, hj₀⟩ := hex_x
        have hxy : x ≠ y := fun heq ↦ hj₀ (heq ▸ hex_y j₀)
        have hp_le : p ≤ g j₀ x := hx (g j₀) (hg_min j₀) hj₀
        rw [← MvPolynomial.mem_monomialUpperSet_iff, hI.mem_monomialUpperSet_pow_iff]
        let g' : Fin m → V →₀ ℕ := fun i ↦ g (j₀.succAbove i)
        refine ⟨g', fun i ↦ (hg_min _).prop, fun v ↦ ?_⟩
        have hv := hg_sum v
        have hsum_v : (∑ j : Fin (m + 1), g j) v = g j₀ v + (∑ i : Fin m, g' i) v := by
          rw [finsupp_sum_apply, finsupp_sum_apply, Fin.sum_univ_succAbove _ j₀]
        rw [hsum_v, Finsupp.add_apply] at hv
        by_cases hvx : v = x
        · subst hvx
          have h1 : (Finsupp.single v p : V →₀ ℕ) v = p := Finsupp.single_eq_same
          have h2 : (Finsupp.single y q : V →₀ ℕ) v = 0 := Finsupp.single_eq_of_ne hxy
          have hγv : γ v = p := by rw [Finsupp.add_apply, h1, h2, add_zero]
          have hle_sum : p + (∑ i : Fin m, g' i) v ≤ β v + p := by
            calc
              p + (∑ i : Fin m, g' i) v ≤ g j₀ v + (∑ i : Fin m, g' i) v :=
                Nat.add_le_add_right hp_le _
              _ ≤ β v + γ v := hv
              _ = β v + p := by rw [hγv]
          have hle_comm : (∑ i : Fin m, g' i) v + p ≤ β v + p := by omega
          exact Nat.le_of_add_le_add_right hle_comm
        · by_cases hvy : v = y
          · subst hvy
            have hsum_y : (∑ i : Fin m, g' i) v = 0 := by
              rw [finsupp_sum_apply]
              exact Finset.sum_eq_zero fun i _ ↦ hex_y _
            change (∑ i : Fin m, g' i) v ≤ β v
            rw [hsum_y]
            exact Nat.zero_le _
          · have h1 : (Finsupp.single x p : V →₀ ℕ) v = 0 := Finsupp.single_eq_of_ne hvx
            have h2 : (Finsupp.single y q : V →₀ ℕ) v = 0 := Finsupp.single_eq_of_ne hvy
            have hγv : γ v = 0 := by rw [Finsupp.add_apply, h1, h2, add_zero]
            have hle_sum : g j₀ v + (∑ i : Fin m, g' i) v ≤ β v := by
              simpa only [hγv, add_zero] using hv
            exact le_trans (Nat.le_add_left _ _) hle_sum
      · push Not at hex_x
        have hsum_le_β : ∑ j : Fin (m + 1), g j ≤ β := fun v ↦ by
          have hv := hg_sum v
          rw [Finsupp.add_apply] at hv
          by_cases hvx : v = x
          · subst hvx
            have h0 : (∑ j : Fin (m + 1), g j) v = 0 := by
              rw [finsupp_sum_apply]; exact Finset.sum_eq_zero fun j _ ↦ hex_x j
            rw [h0]; exact Nat.zero_le _
          · by_cases hvy : v = y
            · subst hvy
              have h0 : (∑ j : Fin (m + 1), g j) v = 0 := by
                rw [finsupp_sum_apply]; exact Finset.sum_eq_zero fun j _ ↦ hex_y j
              rw [h0]; exact Nat.zero_le _
            · have h1 : (Finsupp.single x p : V →₀ ℕ) v = 0 := Finsupp.single_eq_of_ne hvx
              have h2 : (Finsupp.single y q : V →₀ ℕ) v = 0 := Finsupp.single_eq_of_ne hvy
              have hγv : γ v = 0 := by rw [Finsupp.add_apply, h1, h2, add_zero]
              simpa only [hγv, add_zero] using hv
        have hmem_pow : MvPolynomial.monomial β (1 : K) ∈ I ^ (m + 1) := by
          rw [← MvPolynomial.mem_monomialUpperSet_iff, hI.mem_monomialUpperSet_pow_iff]
          exact ⟨g, fun j ↦ (hg_min j).prop, hsum_le_β⟩
        exact Ideal.pow_le_pow_right (Nat.le_succ m) hmem_pow
  · intro hβ
    have hmul : MvPolynomial.monomial (β + γ) (1 : K) =
        MvPolynomial.monomial β 1 * MvPolynomial.monomial γ 1 := by
      rw [MvPolynomial.monomial_mul_monomial, one_mul]
    have hpow_eq : I ^ t = I ^ (t - 1) * I := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ t), pow_succ]
    rw [hmul, hpow_eq]
    exact Ideal.mul_mem_mul hβ hmem.prop

/-- If dividing `J₂` by a singleton `{u}` yields `J₁`, then every associated prime of `J₁` is an
associated prime of `J₂`. -/
theorem associatedPrimes_subset_of_colon_singleton_eq {R : Type*} [CommRing R] {J₁ J₂ : Ideal R}
    {u : R} (h : J₂.colon ({u} : Set R) = J₁) :
    J₁.associatedPrimes ⊆ J₂.associatedPrimes := by
  intro P hP
  rw [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_def] at hP ⊢
  obtain ⟨hP_prime, x, rfl⟩ := hP
  refine ⟨hP_prime, u * x, ?_⟩
  congr 1
  rw [← h]
  ext r
  simp only [Submodule.mem_colon_singleton, smul_eq_mul]
  have heq : r * x * u = r * (u * x) := by ring
  rw [heq]

end ColonPowerReduction

/-! ### 3. Monomial ideal support and disjoint-support power sums -/

section DisjointSupportPowerSum

/-- Variable support `\mathrm{supp}(I)` of an ideal `I : Ideal (MvPolynomial V K)`, defined as the
union of variable supports of its minimal monomial exponents. -/
def monomialIdealSupport {V K : Type*} [CommSemiring K] (I : Ideal (MvPolynomial V K)) : Set V :=
  ⋃ α ∈ MvPolynomial.minimalMonomialExponents I, (α.support : Set V)

/-- Definitional unfolding of `monomialIdealSupport`. -/
theorem monomialIdealSupport_def {V K : Type*} [CommSemiring K] (I : Ideal (MvPolynomial V K)) :
    monomialIdealSupport I =
      ⋃ α ∈ MvPolynomial.minimalMonomialExponents I, (α.support : Set V) := by
  rfl

/-- Membership characterization of `monomialIdealSupport`: `v ∈ monomialIdealSupport I` iff some
minimal monomial exponent `α` of `I` has `α v ≠ 0`. -/
@[simp, grind =]
theorem mem_monomialIdealSupport_iff {V K : Type*} [CommSemiring K]
    {I : Ideal (MvPolynomial V K)} {v : V} :
    v ∈ monomialIdealSupport I ↔ ∃ α ∈ MvPolynomial.minimalMonomialExponents I, α v ≠ 0 := by
  simp [monomialIdealSupport_def]

/-- Over `[Nontrivial K]`, the monomial ideal support of `⊥` is empty. -/
@[simp, grind =]
theorem monomialIdealSupport_bot {V K : Type*} [CommSemiring K] [Nontrivial K] :
    monomialIdealSupport (⊥ : Ideal (MvPolynomial V K)) = ∅ := by
  ext v
  simp only [mem_monomialIdealSupport_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨α, hα, _⟩
  have hmem : α ∈ MvPolynomial.monomialUpperSet (⊥ : Ideal (MvPolynomial V K)) := hα.prop
  rw [MvPolynomial.monomialUpperSet_bot] at hmem
  exact UpperSet.notMem_top hmem

/-- The monomial ideal support of `⊤` is empty. -/
@[simp, grind =]
theorem monomialIdealSupport_top {V K : Type*} [CommSemiring K] :
    monomialIdealSupport (⊤ : Ideal (MvPolynomial V K)) = ∅ := by
  ext v
  simp only [mem_monomialIdealSupport_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨α, hα, hαv⟩
  have h0 : (0 : V →₀ ℕ) ∈ MvPolynomial.monomialUpperSet (⊤ : Ideal (MvPolynomial V K)) :=
    MvPolynomial.mem_monomialUpperSet_iff.mpr Submodule.mem_top
  have heq : α = 0 := (hα.eq_of_le h0 bot_le).symm
  exact hαv (by simp [heq])

/-- Over `[Nontrivial K]`, the monomial ideal support of a binary join `I ⊔ J` of monomial ideals
is contained in `monomialIdealSupport I ∪ monomialIdealSupport J`. -/
theorem monomialIdealSupport_sup_subset {V K : Type*} [CommSemiring K] [Nontrivial K]
    {I J : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hJ : MvPolynomial.IsMonomialIdeal J) :
    monomialIdealSupport (I ⊔ J) ⊆ monomialIdealSupport I ∪ monomialIdealSupport J := by
  intro v hv
  obtain ⟨α, hα, hαv⟩ := mem_monomialIdealSupport_iff.mp hv
  have hspan : I ⊔ J = Ideal.span ((fun β : V →₀ ℕ ↦ MvPolynomial.monomial β (1 : K)) ''
      (MvPolynomial.minimalMonomialExponents I ∪ MvPolynomial.minimalMonomialExponents J)) := by
    conv_lhs => rw [hI.eq_span_minimalMonomialExponents, hJ.eq_span_minimalMonomialExponents]
    rw [← Ideal.span_union, ← Set.image_union]
  rcases MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span hspan hα with
    hαI | hαJ
  · exact Or.inl (mem_monomialIdealSupport_iff.mpr ⟨α, hαI, hαv⟩)
  · exact Or.inr (mem_monomialIdealSupport_iff.mpr ⟨α, hαJ, hαv⟩)

/-- Membership in `monomialUpperSet I` depends only on coordinates in any superset `U` of
`monomialIdealSupport I`. -/
theorem mem_monomialUpperSet_congr_of_support_subset {V K : Type*} [CommSemiring K]
    {I : Ideal (MvPolynomial V K)} {U : Set V} (hU : monomialIdealSupport I ⊆ U)
    {β₁ β₂ : V →₀ ℕ} (h : ∀ v ∈ U, β₁ v = β₂ v) :
    β₁ ∈ MvPolynomial.monomialUpperSet I ↔ β₂ ∈ MvPolynomial.monomialUpperSet I := by
  have himp : ∀ {γ₁ γ₂ : V →₀ ℕ}, (∀ v ∈ U, γ₁ v = γ₂ v) →
      γ₁ ∈ MvPolynomial.monomialUpperSet I → γ₂ ∈ MvPolynomial.monomialUpperSet I := by
    intro γ₁ γ₂ hγ hγ₁
    obtain ⟨α, hαmin, hαγ₁⟩ := MvPolynomial.exists_minimalMonomialExponents_le hγ₁
    have hαγ₂ : α ≤ γ₂ := fun v ↦ by
      by_cases hαv : α v = 0
      · omega
      · exact hγ v (hU (mem_monomialIdealSupport_iff.mpr ⟨α, hαmin, hαv⟩)) ▸ hαγ₁ v
    exact (MvPolynomial.monomialUpperSet I).upper hαγ₂ hαmin.prop
  exact ⟨himp h, himp fun v hv ↦ (h v hv).symm⟩

/-- Over `[Field K] [Finite V]`, the variable generator set `{v : V | X v ∈ P}` of any associated
prime `P ∈ I.associatedPrimes` of a monomial ideal `I` is contained in `monomialIdealSupport I`. -/
theorem varSet_subset_monomialIdealSupport_of_mem_associatedPrimes {V K : Type*} [Field K]
    [Finite V] {I P : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hP : P ∈ I.associatedPrimes) :
    {v : V | MvPolynomial.X v ∈ P} ⊆ monomialIdealSupport I := by
  have hP_quot : P ∈ associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I) :=
    Ideal.ideal_associatedPrimes_eq_quotient I ▸ hP
  have hP_eq : P = MvPolynomial.coordVarIdeal K {v : V | MvPolynomial.X v ∈ P} :=
    hI.eq_coordVarIdeal_of_isAssociatedPrime hP_quot
  obtain ⟨_, α, hcol⟩ := hI.exists_monomial_colon_eq_of_mem_associatedPrimes hP
  rw [hP_eq] at hcol
  intro v hv
  have hlt : α v < MvPolynomial.iDegree I v :=
    MvPolynomial.IsMonomialIdeal.lt_iDegree_of_colon_monomial_eq_coordVarIdeal hcol hv
  have hI_ne : I ≠ ⊥ := by
    intro hbot; subst hbot; simp only [MvPolynomial.iDegree_bot] at hlt; omega
  obtain ⟨γ, hγmin, hγeq⟩ := MvPolynomial.exists_mem_minimalMonomialExponents_iDegree_eq hI hI_ne v
  exact mem_monomialIdealSupport_iff.mpr ⟨γ, hγmin, by omega⟩

/-- Coordinatewise support of any natural power `I ^ t` of a monomial ideal `I` over
`[Nontrivial K]` is contained in `monomialIdealSupport I`. -/
theorem monomialIdealSupport_pow_subset {V K : Type*} [CommSemiring K] [Nontrivial K]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) {t : ℕ} :
    monomialIdealSupport (I ^ t) ⊆ monomialIdealSupport I := by
  intro v hv
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [pow_zero, Ideal.one_eq_top, monomialIdealSupport_top] at hv; exact hv.elim
  · obtain ⟨β, hβmin, hβv⟩ := mem_monomialIdealSupport_iff.mp hv
    obtain ⟨f, hf, hfle⟩ := hI.mem_monomialUpperSet_pow_iff.mp hβmin.prop
    have hex (j : Fin t) : ∃ α ∈ MvPolynomial.minimalMonomialExponents I, α ≤ f j :=
      MvPolynomial.exists_minimalMonomialExponents_le (hf j)
    choose g hg_min hg_le using hex
    have hg_mem : ∑ j : Fin t, g j ∈ MvPolynomial.monomialUpperSet (I ^ t) :=
      hI.mem_monomialUpperSet_pow_iff.mpr ⟨g, fun j ↦ (hg_min j).prop, le_rfl⟩
    have hg_eq : ∑ j : Fin t, g j = β :=
      hβmin.eq_of_le hg_mem ((Finset.sum_le_sum fun j _ ↦ hg_le j).trans hfle)
    have hsum_ne : ∑ j : Fin t, g j v ≠ 0 := by
      rwa [← finsupp_sum_apply, hg_eq]
    obtain ⟨j, _, hjv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    exact mem_monomialIdealSupport_iff.mpr ⟨g j, hg_min j, hjv⟩

private lemma single_add_mem_monomialUpperSet_pow_imp {V K : Type*} [CommSemiring K] [Nontrivial K]
    {M : Ideal (MvPolynomial V K)} (hM : MvPolynomial.IsMonomialIdeal M) {m : ℕ} (hm : 1 ≤ m)
    {u : V} {α : V →₀ ℕ}
    (h : Finsupp.single u 1 + α ∈ MvPolynomial.monomialUpperSet (M ^ m)) :
    α ∈ MvPolynomial.monomialUpperSet (M ^ (m - 1)) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  obtain ⟨f, hf, hfle⟩ := hM.mem_monomialUpperSet_pow_iff.mp h
  by_cases hex : ∃ j : Fin (k + 1), f j u ≠ 0
  · obtain ⟨j₀, hj₀⟩ := hex
    rw [hM.mem_monomialUpperSet_pow_iff]
    let f' : Fin k → V →₀ ℕ := fun i ↦ f (j₀.succAbove i)
    refine ⟨f', fun i ↦ hf _, fun v ↦ ?_⟩
    have hv := hfle v
    have hsum_v : (∑ j : Fin (k + 1), f j) v = f j₀ v + (∑ i : Fin k, f' i) v := by
      rw [finsupp_sum_apply, finsupp_sum_apply, Fin.sum_univ_succAbove _ j₀]
    rw [hsum_v, Finsupp.add_apply] at hv
    by_cases hvu : v = u
    · subst hvu
      have h1 : (Finsupp.single v 1 : V →₀ ℕ) v = 1 := Finsupp.single_eq_same
      have hfj₀ : 1 ≤ f j₀ v := Nat.one_le_iff_ne_zero.mpr hj₀
      have hle : 1 + (∑ i : Fin k, f' i) v ≤ 1 + α v := by
        calc
          1 + (∑ i : Fin k, f' i) v ≤ f j₀ v + (∑ i : Fin k, f' i) v :=
            Nat.add_le_add_right hfj₀ _
          _ ≤ (Finsupp.single v 1 : V →₀ ℕ) v + α v := hv
          _ = 1 + α v := by rw [h1]
      exact Nat.le_of_add_le_add_left hle
    · have hsingle0 : (Finsupp.single u 1 : V →₀ ℕ) v = 0 := Finsupp.single_eq_of_ne hvu
      rw [hsingle0, zero_add] at hv
      exact le_trans (Nat.le_add_left _ _) hv
  · push Not at hex
    have hsum_le : ∑ j : Fin (k + 1), f j ≤ α := fun v ↦ by
      have hv := hfle v
      rw [Finsupp.add_apply] at hv
      by_cases hvu : v = u
      · subst hvu
        have h0 : (∑ j : Fin (k + 1), f j) v = 0 := by
          rw [finsupp_sum_apply]; exact Finset.sum_eq_zero fun j _ ↦ hex j
        rw [h0]; exact Nat.zero_le _
      · have hsingle0 : (Finsupp.single u 1 : V →₀ ℕ) v = 0 := Finsupp.single_eq_of_ne hvu
        rwa [hsingle0, zero_add] at hv
    have hmem_k1 : MvPolynomial.monomial α (1 : K) ∈ M ^ (k + 1) := by
      rw [← MvPolynomial.mem_monomialUpperSet_iff, hM.mem_monomialUpperSet_pow_iff]
      exact ⟨f, hf, hsum_le⟩
    exact MvPolynomial.mem_monomialUpperSet_iff.mpr
      (Ideal.pow_le_pow_right (Nat.le_succ k) hmem_k1)

private lemma mem_coordVarIdeal_X_iff {V K : Type*} [CommSemiring K] [Nontrivial K]
    (T : Set V) (v : V) : MvPolynomial.X v ∈ MvPolynomial.coordVarIdeal K T ↔ v ∈ T := by
  classical
  rw [MvPolynomial.mem_coordVarIdeal_iff, MvPolynomial.X, MvPolynomial.support_monomial,
    ite_eq_right one_ne_zero]
  simp only [Finset.mem_singleton, forall_eq]
  exact ⟨fun ⟨w, hwT, hwne⟩ ↦ by
      by_contra hvT
      have hwv : w ≠ v := fun h ↦ hvT (h ▸ hwT)
      exact hwne (Finsupp.single_eq_of_ne hwv),
    fun hvT ↦ ⟨v, hvT, by simp⟩⟩

private lemma colon_monomial_pow_mem_prev_diff {V K : Type*} [Field K]
    {M : Ideal (MvPolynomial V K)} (hM : MvPolynomial.IsMonomialIdeal M) (hM₀ : M ≠ ⊥)
    {i : ℕ} (hi : 1 ≤ i) {α : V →₀ ℕ} {T : Set V}
    (hcol : (M ^ i).colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) =
      MvPolynomial.coordVarIdeal K T) :
    T.Nonempty ∧ α ∈ (MvPolynomial.monomialUpperSet (M ^ (i - 1)) : Set (V →₀ ℕ)) ∧
      α ∉ (MvPolynomial.monomialUpperSet (M ^ i) : Set (V →₀ ℕ)) := by
  have hnot_mem : α ∉ (MvPolynomial.monomialUpperSet (M ^ i) : Set (V →₀ ℕ)) := by
    intro hα
    apply (MvPolynomial.isPrime_coordVarIdeal K T).ne_top
    rw [← hcol]
    exact eq_top_iff.mpr fun r _ ↦ Submodule.mem_colon_singleton.mpr ((M ^ i).mul_mem_left r hα)
  have hT_ne : T.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    have hle : M ^ i ≤ MvPolynomial.coordVarIdeal K T := by rw [← hcol]; exact Ideal.le_colon
    rw [hemp, MvPolynomial.coordVarIdeal_empty, le_bot_iff] at hle
    exact pow_ne_zero i hM₀ hle
  obtain ⟨u, huT⟩ := hT_ne
  have hu_mem : MvPolynomial.X u ∈
      (M ^ i).colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) :=
    hcol ▸ (mem_coordVarIdeal_X_iff T u).mpr huT
  rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, one_mul] at hu_mem
  exact ⟨⟨u, huT⟩,
    single_add_mem_monomialUpperSet_pow_imp hM hi
      (MvPolynomial.mem_monomialUpperSet_iff.mpr hu_mem),
    hnot_mem⟩

private lemma filter_mem_monomialUpperSet_iff {V K : Type*} [CommSemiring K]
    {I : Ideal (MvPolynomial V K)} {U : Set V} [DecidablePred (· ∈ U)]
    (hU : monomialIdealSupport I ⊆ U) (γ : V →₀ ℕ) :
    γ.filter (· ∈ U) ∈ MvPolynomial.monomialUpperSet I ↔ γ ∈ MvPolynomial.monomialUpperSet I :=
  mem_monomialUpperSet_congr_of_support_subset hU fun _ hv ↦ Finsupp.filter_apply_pos _ _ hv

private lemma filter_add_disjoint_left {V : Type*} {U₁ U₂ : Set V} [DecidablePred (· ∈ U₁)]
    [DecidablePred (· ∈ U₂)] (hdisj : Disjoint U₁ U₂) (α β : V →₀ ℕ) :
    (α.filter (· ∈ U₁) + β.filter (· ∈ U₂)).filter (· ∈ U₁) = α.filter (· ∈ U₁) := by
  ext v
  simp only [Finsupp.add_apply, Finsupp.filter_apply]
  split_ifs with hv₁ hv₂
  · exact False.elim (Set.disjoint_left.mp hdisj hv₁ hv₂)
  · simp
  · rfl

private lemma filter_add_disjoint_right {V : Type*} {U₁ U₂ : Set V} [DecidablePred (· ∈ U₁)]
    [DecidablePred (· ∈ U₂)] (hdisj : Disjoint U₁ U₂) (α β : V →₀ ℕ) :
    (α.filter (· ∈ U₁) + β.filter (· ∈ U₂)).filter (· ∈ U₂) = β.filter (· ∈ U₂) := by
  rw [add_comm]
  exact filter_add_disjoint_left hdisj.symm β α

private lemma mem_monomialUpperSet_sup_pow_disjoint_iff {V K : Type*} [CommSemiring K]
    [Nontrivial K] {I J : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hJ : MvPolynomial.IsMonomialIdeal J) {U₁ U₂ : Set V} [DecidablePred (· ∈ U₁)]
    [DecidablePred (· ∈ U₂)] (hU₁ : monomialIdealSupport I ⊆ U₁)
    (hU₂ : monomialIdealSupport J ⊆ U₂) (hdisj : Disjoint U₁ U₂) {t : ℕ} {γ : V →₀ ℕ} :
    γ ∈ MvPolynomial.monomialUpperSet ((I ⊔ J) ^ t) ↔
      ∃ a ≤ t, γ.filter (· ∈ U₁) ∈ MvPolynomial.monomialUpperSet (I ^ a) ∧
        γ.filter (· ∈ U₂) ∈ MvPolynomial.monomialUpperSet (J ^ (t - a)) := by
  induction t generalizing γ with
  | zero =>
    simp only [pow_zero, Ideal.one_eq_top, MvPolynomial.monomialUpperSet_top, UpperSet.mem_bot,
      Nat.le_zero, exists_eq_left, Nat.sub_self, and_self]
  | succ t ih =>
    rw [pow_succ, ((hI.sup hJ).pow t).mem_monomialUpperSet_mul_iff (hI.sup hJ)]
    constructor
    · rintro ⟨δ₁, hδ₁, δ₂, hδ₂, hle⟩
      obtain ⟨a, hat, haI, haJ⟩ := ih.mp hδ₁
      rw [MvPolynomial.mem_monomialUpperSet_iff, hI.monomial_mem_sup_iff hJ] at hδ₂
      rcases hδ₂ with hδ₂I | hδ₂J
      · refine ⟨a + 1, Nat.add_le_add_right hat 1, ?_, ?_⟩
        · rw [pow_succ, (hI.pow a).mem_monomialUpperSet_mul_iff hI]
          refine ⟨δ₁.filter (· ∈ U₁), haI, δ₂.filter (· ∈ U₁),
            (filter_mem_monomialUpperSet_iff hU₁ δ₂).mpr hδ₂I, fun v ↦ ?_⟩
          rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply, Finsupp.filter_apply]
          split_ifs with hv
          · exact hle v
          · simp
        · rw [Nat.add_sub_add_right]
          refine (MvPolynomial.monomialUpperSet (J ^ (t - a))).upper (fun v ↦ ?_) haJ
          rw [Finsupp.filter_apply, Finsupp.filter_apply]
          split_ifs with hv
          · exact (Nat.le_add_right _ _).trans (hle v)
          · exact le_rfl
      · refine ⟨a, Nat.le_succ_of_le hat, ?_, ?_⟩
        · refine (MvPolynomial.monomialUpperSet (I ^ a)).upper (fun v ↦ ?_) haI
          rw [Finsupp.filter_apply, Finsupp.filter_apply]
          split_ifs with hv
          · exact (Nat.le_add_right _ _).trans (hle v)
          · exact le_rfl
        · have hsub : t + 1 - a = (t - a) + 1 := by omega
          rw [hsub, pow_succ, (hJ.pow (t - a)).mem_monomialUpperSet_mul_iff hJ]
          refine ⟨δ₁.filter (· ∈ U₂), haJ, δ₂.filter (· ∈ U₂),
            (filter_mem_monomialUpperSet_iff hU₂ δ₂).mpr hδ₂J, fun v ↦ ?_⟩
          rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply, Finsupp.filter_apply]
          split_ifs with hv
          · exact hle v
          · simp
    · rintro ⟨a, hat1, haI, haJ⟩
      rcases eq_or_ne a 0 with rfl | ha0
      · simp only [Nat.sub_zero] at haJ
        rw [pow_succ, (hJ.pow t).mem_monomialUpperSet_mul_iff hJ] at haJ
        obtain ⟨β₁, hβ₁, β₂, hβ₂, hβle⟩ := haJ
        refine ⟨γ.filter (· ∈ U₁) + β₁.filter (· ∈ U₂), ?_, β₂.filter (· ∈ U₂), ?_, ?_⟩
        · rw [ih]
          refine ⟨0, Nat.zero_le t, by simp, ?_⟩
          rw [Nat.sub_zero, filter_add_disjoint_right hdisj]
          exact (filter_mem_monomialUpperSet_iff
            ((monomialIdealSupport_pow_subset hJ).trans hU₂) β₁).mpr hβ₁
        · rw [MvPolynomial.mem_monomialUpperSet_iff, hI.monomial_mem_sup_iff hJ]
          exact Or.inr ((filter_mem_monomialUpperSet_iff hU₂ β₂).mpr hβ₂)
        · intro v
          have hv := hβle v
          simp only [Finsupp.add_apply, Finsupp.filter_apply] at hv ⊢
          by_cases hv₁ : v ∈ U₁
          · simp [hv₁, Set.disjoint_left.mp hdisj hv₁]
          · by_cases hv₂ : v ∈ U₂ <;> simp_all
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
        rw [pow_succ, (hI.pow k).mem_monomialUpperSet_mul_iff hI] at haI
        obtain ⟨α₁, hα₁, α₂, hα₂, hαle⟩ := haI
        have hsub : t + 1 - (k + 1) = t - k := by omega
        rw [hsub] at haJ
        refine ⟨α₁.filter (· ∈ U₁) + γ.filter (· ∈ U₂), ?_, α₂.filter (· ∈ U₁), ?_, ?_⟩
        · rw [ih]
          refine ⟨k, by omega, ?_, ?_⟩
          · rw [filter_add_disjoint_left hdisj]
            exact (filter_mem_monomialUpperSet_iff
              ((monomialIdealSupport_pow_subset hI).trans hU₁) α₁).mpr hα₁
          · rwa [filter_add_disjoint_right hdisj]
        · rw [MvPolynomial.mem_monomialUpperSet_iff, hI.monomial_mem_sup_iff hJ]
          exact Or.inl ((filter_mem_monomialUpperSet_iff hU₁ α₂).mpr hα₂)
        · intro v
          have hv := hαle v
          simp only [Finsupp.add_apply, Finsupp.filter_apply] at hv ⊢
          by_cases hv₁ : v ∈ U₁
          · simp only [hv₁, Set.disjoint_left.mp hdisj hv₁, ↓reduceIte, add_zero] at hv ⊢
            exact hv
          · by_cases hv₂ : v ∈ U₂ <;> simp [hv₁, hv₂]

private lemma colon_sup_pow_monomial_add_eq {V K : Type*} [CommSemiring K] [Nontrivial K]
    {I J : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hJ : MvPolynomial.IsMonomialIdeal J) {U₁ U₂ : Set V}
    (hU₁ : monomialIdealSupport I ⊆ U₁) (hU₂ : monomialIdealSupport J ⊆ U₂)
    (hdisj : Disjoint U₁ U₂) {t i : ℕ} (hi1 : 1 ≤ i) (hit : i ≤ t) {α β : V →₀ ℕ}
    (hα_supp : (α.support : Set V) ⊆ U₁) (hβ_supp : (β.support : Set V) ⊆ U₂)
    (hα_prev : α ∈ MvPolynomial.monomialUpperSet (I ^ (i - 1)))
    (hβ_prev : β ∈ MvPolynomial.monomialUpperSet (J ^ (t - i))) :
    ((I ⊔ J) ^ t).colon ({MvPolynomial.monomial (α + β) (1 : K)} : Set (MvPolynomial V K)) =
      (I ^ i).colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) ⊔
        (J ^ (t - i + 1)).colon ({MvPolynomial.monomial β (1 : K)} : Set (MvPolynomial V K)) := by
  classical
  have hL := ((hI.sup hJ).pow t).isMonomialIdeal_colon_singleton_monomial (α + β)
  have hR₁ := (hI.pow i).isMonomialIdeal_colon_singleton_monomial α
  have hR₂ := (hJ.pow (t - i + 1)).isMonomialIdeal_colon_singleton_monomial β
  refine (hL.ext_iff (hR₁.sup hR₂)).mpr fun δ ↦ ?_
  rw [hR₁.monomial_mem_sup_iff hR₂]
  simp only [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.monomial_mul_monomial,
    one_mul, ← MvPolynomial.mem_monomialUpperSet_iff]
  rw [mem_monomialUpperSet_sup_pow_disjoint_iff hI hJ hU₁ hU₂ hdisj]
  have hβ_zero_U₁ : ∀ v ∈ U₁, β v = 0 := fun v hv₁ ↦ by
    by_contra hne
    exact Set.disjoint_left.mp hdisj hv₁ (hβ_supp (Finsupp.mem_support_iff.mpr hne))
  have hα_zero_U₂ : ∀ v ∈ U₂, α v = 0 := fun v hv₂ ↦ by
    by_contra hne
    exact Set.disjoint_left.mp hdisj (hα_supp (Finsupp.mem_support_iff.mpr hne)) hv₂
  constructor
  · rintro ⟨a, hat, haI, haJ⟩
    by_cases hai : i ≤ a
    · refine Or.inl (Ideal.pow_le_pow_right hai ?_)
      exact (mem_monomialUpperSet_congr_of_support_subset
        ((monomialIdealSupport_pow_subset hI).trans hU₁)
        (fun v hv₁ ↦ by simp [Finsupp.filter_apply_pos _ _ hv₁, hβ_zero_U₁ v hv₁])).mp haI
    · refine Or.inr (Ideal.pow_le_pow_right (by omega : t - i + 1 ≤ t - a) ?_)
      exact (mem_monomialUpperSet_congr_of_support_subset
        ((monomialIdealSupport_pow_subset hJ).trans hU₂)
        (fun v hv₂ ↦ by simp [Finsupp.filter_apply_pos _ _ hv₂, hα_zero_U₂ v hv₂])).mp haJ
  · rintro (hδI | hδJ)
    · refine ⟨i, hit, ?_, ?_⟩
      · exact (mem_monomialUpperSet_congr_of_support_subset
          ((monomialIdealSupport_pow_subset hI).trans hU₁)
          (fun v hv₁ ↦ by simp [Finsupp.filter_apply_pos _ _ hv₁, hβ_zero_U₁ v hv₁])).mpr hδI
      · refine (MvPolynomial.monomialUpperSet (J ^ (t - i))).upper (fun v ↦ ?_) hβ_prev
        by_cases hv₂ : v ∈ U₂
        · simp [Finsupp.filter_apply_pos _ _ hv₂, hα_zero_U₂ v hv₂]
        · have hβ0 : β v = 0 := by
            by_contra hne; exact hv₂ (hβ_supp (Finsupp.mem_support_iff.mpr hne))
          simp [hβ0]
    · refine ⟨i - 1, by omega, ?_, ?_⟩
      · refine (MvPolynomial.monomialUpperSet (I ^ (i - 1))).upper (fun v ↦ ?_) hα_prev
        by_cases hv₁ : v ∈ U₁
        · simp [Finsupp.filter_apply_pos _ _ hv₁, hβ_zero_U₁ v hv₁]
        · have hα0 : α v = 0 := by
            by_contra hne; exact hv₁ (hα_supp (Finsupp.mem_support_iff.mpr hne))
          simp [hα0]
      · have hsub : t - (i - 1) = t - i + 1 := by omega
        rw [hsub]
        exact (mem_monomialUpperSet_congr_of_support_subset
          ((monomialIdealSupport_pow_subset hJ).trans hU₂)
          (fun v hv₂ ↦ by simp [Finsupp.filter_apply_pos _ _ hv₂, hα_zero_U₂ v hv₂])).mpr hδJ

private lemma associatedPrimes_top_eq_empty {R : Type*} [CommSemiring R] :
    (⊤ : Ideal R).associatedPrimes = ∅ := by
  ext P
  simp only [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_def,
    Set.mem_empty_iff_false, iff_false, not_and, not_exists]
  intro hP x hx
  have hcol : (⊤ : Ideal R).colon {x} = ⊤ :=
    eq_top_iff.mpr fun r _ ↦ Submodule.mem_colon_singleton.mpr Submodule.mem_top
  rw [hcol, Ideal.radical_top] at hx
  exact hP.ne_top hx

private lemma colon_part_eq_coordVarIdeal_inter {V K : Type*} [Field K]
    {M : Ideal (MvPolynomial V K)} (hM : MvPolynomial.IsMonomialIdeal M) {U : Set V}
    (hU : monomialIdealSupport M ⊆ U) (α : V →₀ ℕ)
    {Q : Ideal (MvPolynomial V K)} (hQ : MvPolynomial.IsMonomialIdeal Q)
    (hQ_not_U : ∀ v ∈ U, MvPolynomial.X v ∉ Q) {T : Set V}
    (hsplit : MvPolynomial.coordVarIdeal K T =
      M.colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) ⊔ Q) :
    M.colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) =
      MvPolynomial.coordVarIdeal K (T ∩ U) := by
  classical
  have hmonL := hM.isMonomialIdeal_colon_singleton_monomial α
  have hmonR := MvPolynomial.isMonomialIdeal_coordVarIdeal K (T ∩ U)
  refine (hmonL.ext_iff hmonR).mpr fun δ ↦ ?_
  constructor
  · intro hδ
    rw [MvPolynomial.mem_coordVarIdeal_iff]
    intro m hm
    have hm_eq : m = δ := by
      rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hm
      exact hm
    subst hm_eq
    rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.monomial_mul_monomial, one_mul,
      ← MvPolynomial.mem_monomialUpperSet_iff] at hδ
    obtain ⟨μ, hμmin, hμ_le⟩ := MvPolynomial.exists_minimalMonomialExponents_le hδ
    have hμ_col : MvPolynomial.monomial (μ - α) (1 : K) ∈
        M.colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.monomial_mul_monomial, one_mul,
        ← MvPolynomial.mem_monomialUpperSet_iff]
      refine (MvPolynomial.monomialUpperSet M).upper (fun w ↦ ?_) hμmin.prop
      rw [Finsupp.add_apply, Finsupp.tsub_apply]; omega
    have hμ_T : MvPolynomial.monomial (μ - α) (1 : K) ∈ MvPolynomial.coordVarIdeal K T := by
      rw [hsplit]; exact Ideal.mem_sup_left hμ_col
    rw [MvPolynomial.mem_coordVarIdeal_iff] at hμ_T
    have hsupp : μ - α ∈ (MvPolynomial.monomial (μ - α) (1 : K)).support := by
      rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton]
    obtain ⟨v, hvT, hv_ne⟩ := hμ_T (μ - α) hsupp
    rw [Finsupp.tsub_apply] at hv_ne
    have hμv_ne : μ v ≠ 0 := by omega
    have hvU : v ∈ U := hU (mem_monomialIdealSupport_iff.mpr ⟨μ, hμmin, hμv_ne⟩)
    have hδv_ne : m v ≠ 0 := by
      have hv_le := hμ_le v
      rw [Finsupp.add_apply] at hv_le
      omega
    exact ⟨v, ⟨hvT, hvU⟩, hδv_ne⟩
  · rw [MvPolynomial.coordVarIdeal_def]
    intro hδ
    refine Ideal.span_le.mpr ?_ hδ
    rintro _ ⟨v, ⟨hvT, hvU⟩, rfl⟩
    have hv_mem : MvPolynomial.X v ∈ MvPolynomial.coordVarIdeal K T :=
      (mem_coordVarIdeal_X_iff T v).mpr hvT
    rw [hsplit, MvPolynomial.X, hmonL.monomial_mem_sup_iff hQ] at hv_mem
    exact hv_mem.resolve_right fun hvQ ↦ hQ_not_U v hvU (by rwa [MvPolynomial.X])

/-- **Associated primes of powers of sums of disjoint-support nonzero monomial ideals.** Over a
field `K` and finite variable set `V`, if `I` and `J` are nonzero monomial ideals with disjoint
supports and `1 ≤ t`, then
`((I ⊔ J) ^ t).associatedPrimes = ⋃ i ∈ Finset.Icc 1 t,
  {p ⊔ q | (p ∈ (I ^ i).associatedPrimes) (q ∈ (J ^ (t - i + 1)).associatedPrimes)}`. -/
theorem associatedPrimes_sup_pow {V K : Type*} [Field K] [Finite V]
    {I J : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hJ : MvPolynomial.IsMonomialIdeal J) (hI₀ : I ≠ ⊥) (hJ₀ : J ≠ ⊥)
    (hdisj : Disjoint (monomialIdealSupport I) (monomialIdealSupport J)) {t : ℕ} (ht : 1 ≤ t) :
    ((I ⊔ J) ^ t).associatedPrimes =
      ⋃ i ∈ Finset.Icc 1 t,
        {p ⊔ q | (p ∈ (I ^ i).associatedPrimes)
          (q ∈ (J ^ (t - i + 1)).associatedPrimes)} := by
  classical
  by_cases hItop : I = ⊤
  · subst hItop
    rw [top_sup_eq, Ideal.top_pow, associatedPrimes_top_eq_empty]
    symm
    ext P
    simp [Ideal.top_pow, associatedPrimes_top_eq_empty]
  by_cases hJtop : J = ⊤
  · subst hJtop
    rw [sup_top_eq, Ideal.top_pow, associatedPrimes_top_eq_empty]
    symm
    ext P
    simp [Ideal.top_pow, associatedPrimes_top_eq_empty]
  set U₁ : Set V := monomialIdealSupport I
  set U₂ : Set V := monomialIdealSupport J
  refine Set.Subset.antisymm ?_ ?_
  · intro P hP
    obtain ⟨_, γ₀, hcol₀⟩ :=
      ((hI.sup hJ).pow t).exists_monomial_colon_eq_of_mem_associatedPrimes hP
    set T : Set V := {v : V | MvPolynomial.X v ∈ P}
    have hP_eq : P = MvPolynomial.coordVarIdeal K T :=
      ((hI.sup hJ).pow t).eq_coordVarIdeal_of_isAssociatedPrime
        (Ideal.ideal_associatedPrimes_eq_quotient ((I ⊔ J) ^ t) ▸ hP)
    rw [hP_eq] at hcol₀
    have hT_sub : T ⊆ U₁ ∪ U₂ :=
      (varSet_subset_monomialIdealSupport_of_mem_associatedPrimes ((hI.sup hJ).pow t) hP).trans
        ((monomialIdealSupport_pow_subset (hI.sup hJ)).trans
          (monomialIdealSupport_sup_subset hI hJ))
    let α : V →₀ ℕ := γ₀.filter (· ∈ U₁)
    let β : V →₀ ℕ := γ₀.filter (· ∈ U₂)
    have hα_supp : (α.support : Set V) ⊆ U₁ := fun v hv ↦ (Finset.mem_filter.mp hv).2
    have hβ_supp : (β.support : Set V) ⊆ U₂ := fun v hv ↦ (Finset.mem_filter.mp hv).2
    have hα_filt_eq : (α + β).filter (· ∈ U₁) = α := filter_add_disjoint_left hdisj γ₀ γ₀
    have hβ_filt_eq : (α + β).filter (· ∈ U₂) = β := filter_add_disjoint_right hdisj γ₀ γ₀
    have hcol_αβ :
        ((I ⊔ J) ^ t).colon ({MvPolynomial.monomial (α + β) (1 : K)} : Set (MvPolynomial V K)) =
          MvPolynomial.coordVarIdeal K T := by
      rw [← hcol₀]
      have hL₁ := ((hI.sup hJ).pow t).isMonomialIdeal_colon_singleton_monomial (α + β)
      have hL₂ := ((hI.sup hJ).pow t).isMonomialIdeal_colon_singleton_monomial γ₀
      refine (hL₁.ext_iff hL₂).mpr fun δ ↦ ?_
      simp only [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.monomial_mul_monomial,
        one_mul, ← MvPolynomial.mem_monomialUpperSet_iff]
      refine mem_monomialUpperSet_congr_of_support_subset
        ((monomialIdealSupport_pow_subset (hI.sup hJ)).trans
          (monomialIdealSupport_sup_subset hI hJ)) fun v hv ↦ ?_
      simp only [α, β, Finsupp.add_apply, Finsupp.filter_apply]
      rcases hv with hv₁ | hv₂
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hv₁)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (Set.disjoint_left.mp hdisj hv₁ h)), add_zero]
      · have hv_not₁ : v ∉ U₁ := fun h ↦ Set.disjoint_left.mp hdisj h hv₂
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hv_not₁ h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hv₂)), zero_add]
    have hαβ_not : α + β ∉ MvPolynomial.monomialUpperSet ((I ⊔ J) ^ t) := by
      intro hmem
      apply (MvPolynomial.isPrime_coordVarIdeal K T).ne_top
      rw [← hcol_αβ]
      exact eq_top_iff.mpr fun r _ ↦
        Submodule.mem_colon_singleton.mpr (((I ⊔ J) ^ t).mul_mem_left r hmem)
    have hex_u₁ : ∃ u₁ ∈ T, u₁ ∈ U₁ := by
      by_contra! hno
      have hI_le_rad : I ≤ ((I ⊔ J) ^ t).radical := by
        rw [Ideal.radical_pow _ (by omega)]
        exact le_sup_left.trans Ideal.le_radical
      have hI_le_T : I ≤ MvPolynomial.coordVarIdeal K T :=
        hI_le_rad.trans
          ((MvPolynomial.isPrime_coordVarIdeal K T).radical_le_iff.mpr (hcol_αβ ▸ Ideal.le_colon))
      obtain ⟨μ, hμmin⟩ : (MvPolynomial.minimalMonomialExponents I).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        apply hI₀
        rw [hI.eq_span_minimalMonomialExponents, hemp, Set.image_empty, Ideal.span_empty]
      have hμ_mem : MvPolynomial.monomial μ (1 : K) ∈ MvPolynomial.coordVarIdeal K T :=
        hI_le_T hμmin.prop
      rw [MvPolynomial.mem_coordVarIdeal_iff] at hμ_mem
      have hsupp : μ ∈ (MvPolynomial.monomial μ (1 : K)).support := by
        rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton]
      obtain ⟨w, hwT, hwμ⟩ := hμ_mem μ hsupp
      exact hno w hwT (mem_monomialIdealSupport_iff.mpr ⟨μ, hμmin, hwμ⟩)
    obtain ⟨u₁, hu₁T, hu₁U₁⟩ := hex_u₁
    have hu₁_mem : Finsupp.single u₁ 1 + (α + β) ∈ MvPolynomial.monomialUpperSet ((I ⊔ J) ^ t) := by
      have hx : MvPolynomial.X u₁ ∈
          ((I ⊔ J) ^ t).colon ({MvPolynomial.monomial (α + β) (1 : K)} : Set (MvPolynomial V K)) :=
        hcol_αβ ▸ (mem_coordVarIdeal_X_iff T u₁).mpr hu₁T
      rwa [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul, ← MvPolynomial.mem_monomialUpperSet_iff] at hx
    obtain ⟨a, hat, haI_step, haJ_step⟩ :=
      (mem_monomialUpperSet_sup_pow_disjoint_iff hI hJ Set.Subset.rfl Set.Subset.rfl hdisj).mp
        hu₁_mem
    rw [Finsupp.filter_add, Finsupp.filter_single_of_pos (p := (· ∈ U₁)) hu₁U₁,
      hα_filt_eq] at haI_step
    rw [Finsupp.filter_add,
      Finsupp.filter_single_of_neg (p := (· ∈ U₂)) (Set.disjoint_left.mp hdisj hu₁U₁),
      zero_add, hβ_filt_eq] at haJ_step
    have ha_pos : 1 ≤ a := by
      rcases eq_or_ne a 0 with rfl | ha0
      · exfalso
        have hJ_mem : (α + β).filter (· ∈ U₂) ∈ MvPolynomial.monomialUpperSet (J ^ t) := by
          rw [hβ_filt_eq]
          simpa only [tsub_zero] using haJ_step
        have h0mem : α + β ∈ MvPolynomial.monomialUpperSet ((I ⊔ J) ^ t) :=
          (mem_monomialUpperSet_sup_pow_disjoint_iff hI hJ Set.Subset.rfl Set.Subset.rfl hdisj).mpr
            ⟨0, Nat.zero_le t, by simp, by simpa only [tsub_zero] using hJ_mem⟩
        exact hαβ_not h0mem
      · omega
    have hα_prev : α ∈ MvPolynomial.monomialUpperSet (I ^ (a - 1)) :=
      single_add_mem_monomialUpperSet_pow_imp hI ha_pos haI_step
    have hα_not_a : α ∉ MvPolynomial.monomialUpperSet (I ^ a) := fun hαa ↦
      hαβ_not ((mem_monomialUpperSet_sup_pow_disjoint_iff hI hJ Set.Subset.rfl Set.Subset.rfl
        hdisj).mpr ⟨a, hat, hα_filt_eq.symm ▸ hαa, hβ_filt_eq.symm ▸ haJ_step⟩)
    have hβ_not_a : β ∉ MvPolynomial.monomialUpperSet (J ^ (t - a + 1)) := fun hβ_mem ↦
      hαβ_not ((mem_monomialUpperSet_sup_pow_disjoint_iff hI hJ Set.Subset.rfl Set.Subset.rfl
        hdisj).mpr ⟨a - 1, by omega, hα_filt_eq.symm ▸ hα_prev,
          by rwa [hβ_filt_eq, show t - (a - 1) = t - a + 1 by omega]⟩)
    have hsplit := colon_sup_pow_monomial_add_eq hI hJ Set.Subset.rfl Set.Subset.rfl hdisj ha_pos
      hat hα_supp hβ_supp hα_prev haJ_step
    rw [hcol_αβ] at hsplit
    have hQ_not_U₁ : ∀ v ∈ U₁, MvPolynomial.X v ∉
        (J ^ (t - a + 1)).colon ({MvPolynomial.monomial β (1 : K)} : Set (MvPolynomial V K)) := by
      intro v hv₁ hvJ
      rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul, ← MvPolynomial.mem_monomialUpperSet_iff] at hvJ
      have hv_not_U₂ : v ∉ U₂ := Set.disjoint_left.mp hdisj hv₁
      exact hβ_not_a ((mem_monomialUpperSet_congr_of_support_subset
        (monomialIdealSupport_pow_subset hJ) fun w hw₂ ↦ by
          have hwv : w ≠ v := fun heq ↦ hv_not_U₂ (heq ▸ hw₂)
          have h0 : (Finsupp.single v 1 : V →₀ ℕ) w = 0 := Finsupp.single_eq_of_ne hwv
          rw [Finsupp.add_apply, h0, zero_add]).mp hvJ)
    have hP_not_U₂ : ∀ v ∈ U₂, MvPolynomial.X v ∉
        (I ^ a).colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) := by
      intro v hv₂ hvI
      rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul, ← MvPolynomial.mem_monomialUpperSet_iff] at hvI
      have hv_not_U₁ : v ∉ U₁ := fun h ↦ Set.disjoint_left.mp hdisj h hv₂
      exact hα_not_a ((mem_monomialUpperSet_congr_of_support_subset
        (monomialIdealSupport_pow_subset hI) fun w hw₁ ↦ by
          have hwv : w ≠ v := fun heq ↦ hv_not_U₁ (heq ▸ hw₁)
          have h0 : (Finsupp.single v 1 : V →₀ ℕ) w = 0 := Finsupp.single_eq_of_ne hwv
          rw [Finsupp.add_apply, h0, zero_add]).mp hvI)
    have hcolI_eq := colon_part_eq_coordVarIdeal_inter (hI.pow a)
      (monomialIdealSupport_pow_subset hI) α
      ((hJ.pow (t - a + 1)).isMonomialIdeal_colon_singleton_monomial β) hQ_not_U₁ hsplit
    have hsplit_comm : MvPolynomial.coordVarIdeal K T =
        (J ^ (t - a + 1)).colon ({MvPolynomial.monomial β (1 : K)} : Set (MvPolynomial V K)) ⊔
          (I ^ a).colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) := by
      rw [hsplit, sup_comm]
    have hcolJ_eq := colon_part_eq_coordVarIdeal_inter (hJ.pow (t - a + 1))
      (monomialIdealSupport_pow_subset hJ) β
      ((hI.pow a).isMonomialIdeal_colon_singleton_monomial α) hP_not_U₂ hsplit_comm
    refine Set.mem_iUnion₂.mpr ⟨a, Finset.mem_Icc.mpr ⟨ha_pos, hat⟩,
      MvPolynomial.coordVarIdeal K (T ∩ U₁),
      ((hI.pow a).mem_associatedPrimes_iff_exists_monomial_colon _).mpr ⟨α, hcolI_eq⟩,
      MvPolynomial.coordVarIdeal K (T ∩ U₂),
      ((hJ.pow (t - a + 1)).mem_associatedPrimes_iff_exists_monomial_colon _).mpr ⟨β, hcolJ_eq⟩,
      ?_⟩
    rw [← MvPolynomial.coordVarIdeal_union, hP_eq]
    congr 1; ext v
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hv ↦ (hT_sub hv).elim (fun h1 ↦ Or.inl ⟨hv, h1⟩) (fun h2 ↦ Or.inr ⟨hv, h2⟩)⟩
  · intro x hx
    obtain ⟨i, hi_mem, p, hp, q, hq, rfl⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hi1, hit⟩ := Finset.mem_Icc.mp hi_mem
    set T₁ : Set V := {v : V | MvPolynomial.X v ∈ p}
    set T₂ : Set V := {v : V | MvPolynomial.X v ∈ q}
    have hp_eq : p = MvPolynomial.coordVarIdeal K T₁ :=
      (hI.pow i).eq_coordVarIdeal_of_isAssociatedPrime
        (Ideal.ideal_associatedPrimes_eq_quotient (I ^ i) ▸ hp)
    have hq_eq : q = MvPolynomial.coordVarIdeal K T₂ :=
      (hJ.pow (t - i + 1)).eq_coordVarIdeal_of_isAssociatedPrime
        (Ideal.ideal_associatedPrimes_eq_quotient (J ^ (t - i + 1)) ▸ hq)
    obtain ⟨_, α₀, hcol_p₀⟩ := (hI.pow i).exists_monomial_colon_eq_of_mem_associatedPrimes hp
    obtain ⟨_, β₀, hcol_q₀⟩ :=
      (hJ.pow (t - i + 1)).exists_monomial_colon_eq_of_mem_associatedPrimes hq
    rw [hp_eq] at hcol_p₀
    rw [hq_eq] at hcol_q₀
    let α : V →₀ ℕ := α₀.filter (· ∈ U₁)
    let β : V →₀ ℕ := β₀.filter (· ∈ U₂)
    have hα_supp : (α.support : Set V) ⊆ U₁ := fun v hv ↦ (Finset.mem_filter.mp hv).2
    have hβ_supp : (β.support : Set V) ⊆ U₂ := fun v hv ↦ (Finset.mem_filter.mp hv).2
    have hcol_p :
        (I ^ i).colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) =
          MvPolynomial.coordVarIdeal K T₁ := by
      rw [← hcol_p₀]
      refine (((hI.pow i).isMonomialIdeal_colon_singleton_monomial α).ext_iff
        ((hI.pow i).isMonomialIdeal_colon_singleton_monomial α₀)).mpr fun δ ↦ ?_
      simp only [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.monomial_mul_monomial,
        one_mul, ← MvPolynomial.mem_monomialUpperSet_iff]
      exact mem_monomialUpperSet_congr_of_support_subset (monomialIdealSupport_pow_subset hI)
        fun v hv₁ ↦ by
          rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.filter_apply_pos (· ∈ U₁) α₀ hv₁]
    have hcol_q :
        (J ^ (t - i + 1)).colon ({MvPolynomial.monomial β (1 : K)} : Set (MvPolynomial V K)) =
          MvPolynomial.coordVarIdeal K T₂ := by
      rw [← hcol_q₀]
      refine (((hJ.pow (t - i + 1)).isMonomialIdeal_colon_singleton_monomial β).ext_iff
        ((hJ.pow (t - i + 1)).isMonomialIdeal_colon_singleton_monomial β₀)).mpr fun δ ↦ ?_
      simp only [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.monomial_mul_monomial,
        one_mul, ← MvPolynomial.mem_monomialUpperSet_iff]
      exact mem_monomialUpperSet_congr_of_support_subset (monomialIdealSupport_pow_subset hJ)
        fun v hv₂ ↦ by
          rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.filter_apply_pos (· ∈ U₂) β₀ hv₂]
    obtain ⟨_, hα_prev, _⟩ := colon_monomial_pow_mem_prev_diff hI hI₀ hi1 hcol_p
    obtain ⟨_, hβ_prev0, _⟩ :=
      colon_monomial_pow_mem_prev_diff hJ hJ₀ (by omega : 1 ≤ t - i + 1) hcol_q
    have hsplit := colon_sup_pow_monomial_add_eq hI hJ Set.Subset.rfl Set.Subset.rfl hdisj hi1 hit
      hα_supp hβ_supp hα_prev (by simpa using hβ_prev0)
    rw [hp_eq, hq_eq, ← MvPolynomial.coordVarIdeal_union]
    refine (((hI.sup hJ).pow t).mem_associatedPrimes_iff_exists_monomial_colon _).mpr ⟨α + β, ?_⟩
    rw [hsplit, hcol_p, hcol_q, MvPolynomial.coordVarIdeal_union]

private lemma isMonomialIdeal_finsetSup {ι V K : Type*} [CommSemiring K] (s : Finset ι)
    (J : ι → Ideal (MvPolynomial V K)) (hJ : ∀ a ∈ s, MvPolynomial.IsMonomialIdeal (J a)) :
    MvPolynomial.IsMonomialIdeal (s.sup J) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.sup_insert]
    exact (hJ a (Finset.mem_insert_self a s')).sup
      (ih fun b hb ↦ hJ b (Finset.mem_insert_of_mem hb))

private lemma monomialIdealSupport_finsetSup_subset {ι V K : Type*} [CommSemiring K] [Nontrivial K]
    {s : Finset ι} (hs : s.Nonempty) {U : ι → Set V} {J : ι → Ideal (MvPolynomial V K)}
    (hJ_mon : ∀ a ∈ s, MvPolynomial.IsMonomialIdeal (J a))
    (hJ_supp : ∀ a ∈ s, monomialIdealSupport (J a) ⊆ U a) :
    monomialIdealSupport (s.sup J) ⊆ ⋃ a ∈ s, U a := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hJ_supp a (Finset.mem_singleton_self a)
  | cons a s' has' hs' ih =>
    have hJ_mon' : ∀ b ∈ s', MvPolynomial.IsMonomialIdeal (J b) :=
      fun b hb ↦ hJ_mon b (Finset.mem_cons_of_mem hb)
    have hsub : monomialIdealSupport (s'.sup J) ⊆ ⋃ b ∈ s', U b :=
      ih hJ_mon' fun b hb ↦ hJ_supp b (Finset.mem_cons_of_mem hb)
    rw [Finset.sup_cons]
    refine (monomialIdealSupport_sup_subset (hJ_mon a (Finset.mem_cons_self a s'))
      (isMonomialIdeal_finsetSup s' J hJ_mon')).trans ?_
    intro v hv
    simp only [Finset.mem_cons, Set.mem_iUnion, exists_prop]
    rcases hv with hv₁ | hv₂
    · exact ⟨a, Or.inl rfl, hJ_supp a (Finset.mem_cons_self a s') hv₁⟩
    · obtain ⟨b, hb, hbv⟩ := Set.mem_iUnion₂.mp (hsub hv₂)
      exact ⟨b, Or.inr hb, hbv⟩

/-- **Finite-family disjoint-support power sum criterion for coordinate-variable primes.** Over a
field `K` and finite variable set `V`, let `s : Finset ι` be nonempty, `U : ι → Set V` pairwise
disjoint on `s`, `J : ι → Ideal (MvPolynomial V K)` nonzero monomial ideals with
`monomialIdealSupport (J a) ⊆ U a`, and `C : ι → Set V` with `C a ⊆ U a`. For `1 ≤ t`,
`coordVarIdeal K (⋃ a ∈ s, C a) ∈ ((s.sup J) ^ t).associatedPrimes` iff there exist exponents
`f : ι → ℕ` with `1 ≤ f a`, `coordVarIdeal K (C a) ∈ (J a ^ f a).associatedPrimes` for all `a ∈ s`,
and `(∑ a ∈ s, (f a - 1)) + 1 = t`. -/
theorem coordVarIdeal_mem_associatedPrimes_finsetSup_pow_iff {ι V K : Type*} [Field K] [Finite V]
    {s : Finset ι} (hs : s.Nonempty) {U : ι → Set V}
    (hU : (s : Set ι).PairwiseDisjoint U) {J : ι → Ideal (MvPolynomial V K)}
    (hJ_mon : ∀ a ∈ s, MvPolynomial.IsMonomialIdeal (J a)) (hJ_ne : ∀ a ∈ s, J a ≠ ⊥)
    (hJ_supp : ∀ a ∈ s, monomialIdealSupport (J a) ⊆ U a) {C : ι → Set V}
    (hC : ∀ a ∈ s, C a ⊆ U a) {t : ℕ} (ht : 1 ≤ t) :
    MvPolynomial.coordVarIdeal K (⋃ a ∈ s, C a) ∈ ((s.sup J) ^ t).associatedPrimes ↔
      ∃ f : ι → ℕ,
        (∀ a ∈ s, 1 ≤ f a ∧ MvPolynomial.coordVarIdeal K (C a) ∈ (J a ^ f a).associatedPrimes) ∧
          (∑ a ∈ s, (f a - 1)) + 1 = t := by
  classical
  have hcoord_inj {A B : Set V}
      (heq : MvPolynomial.coordVarIdeal K A = MvPolynomial.coordVarIdeal K B) : A = B := by
    ext v
    have heqv : MvPolynomial.X v ∈ MvPolynomial.coordVarIdeal K A ↔
        MvPolynomial.X v ∈ MvPolynomial.coordVarIdeal K B := by rw [heq]
    rwa [mem_coordVarIdeal_X_iff, mem_coordVarIdeal_X_iff] at heqv
  induction hs using Finset.Nonempty.cons_induction generalizing t with
  | singleton a =>
    simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Finset.sup_singleton, forall_eq,
      Finset.sum_singleton]
    refine ⟨fun h ↦ ⟨fun _ ↦ t, ⟨ht, h⟩, ?_⟩, ?_⟩
    · simp; omega
    · rintro ⟨f, ⟨_, hf_mem⟩, hf_eq⟩
      have hft : f a = t := by omega
      rwa [← hft]
  | cons a s' has' hs' ih =>
    have hU' : (s' : Set ι).PairwiseDisjoint U :=
      hU.subset (Finset.coe_subset.mpr (Finset.subset_cons has'))
    have hJ_mon' : ∀ b ∈ s', MvPolynomial.IsMonomialIdeal (J b) :=
      fun b hb ↦ hJ_mon b (Finset.mem_cons_of_mem hb)
    have hJ_ne' : ∀ b ∈ s', J b ≠ ⊥ := fun b hb ↦ hJ_ne b (Finset.mem_cons_of_mem hb)
    have hJ_supp' : ∀ b ∈ s', monomialIdealSupport (J b) ⊆ U b :=
      fun b hb ↦ hJ_supp b (Finset.mem_cons_of_mem hb)
    have hC' : ∀ b ∈ s', C b ⊆ U b := fun b hb ↦ hC b (Finset.mem_cons_of_mem hb)
    have hsup_mon' : MvPolynomial.IsMonomialIdeal (s'.sup J) :=
      isMonomialIdeal_finsetSup s' J hJ_mon'
    have hsup_ne' : s'.sup J ≠ ⊥ := by
      obtain ⟨b₀, hb₀⟩ := hs'
      intro hbot
      exact hJ_ne' b₀ hb₀ (le_bot_iff.mp (hbot ▸ Finset.le_sup hb₀))
    have hsup_supp' : monomialIdealSupport (s'.sup J) ⊆ ⋃ b ∈ s', U b :=
      monomialIdealSupport_finsetSup_subset hs' hJ_mon' hJ_supp'
    have hdisj_U : Disjoint (U a) (⋃ b ∈ s', U b) := by
      rw [Set.disjoint_iUnion₂_right]
      exact fun b hb ↦ hU (Finset.mem_cons_self a s') (Finset.mem_cons_of_mem hb)
        (fun heq ↦ has' (heq ▸ hb))
    have hdisj_as' : Disjoint (monomialIdealSupport (J a)) (monomialIdealSupport (s'.sup J)) :=
      Disjoint.mono (hJ_supp a (Finset.mem_cons_self a s')) hsup_supp' hdisj_U
    have ha_mon : MvPolynomial.IsMonomialIdeal (J a) := hJ_mon a (Finset.mem_cons_self a s')
    have ha_ne : J a ≠ ⊥ := hJ_ne a (Finset.mem_cons_self a s')
    rw [Finset.sup_cons, associatedPrimes_sup_pow ha_mon hsup_mon' ha_ne hsup_ne' hdisj_as' ht]
    constructor
    · intro hmem
      obtain ⟨i, hi_mem, p, hp, q, hq, hpq_eq⟩ := Set.mem_iUnion₂.mp hmem
      obtain ⟨hi1, hit⟩ := Finset.mem_Icc.mp hi_mem
      set T₁ : Set V := {v : V | MvPolynomial.X v ∈ p}
      set T₂ : Set V := {v : V | MvPolynomial.X v ∈ q}
      have hp_eq : p = MvPolynomial.coordVarIdeal K T₁ :=
        (ha_mon.pow i).eq_coordVarIdeal_of_isAssociatedPrime
          (Ideal.ideal_associatedPrimes_eq_quotient (J a ^ i) ▸ hp)
      have hq_eq : q = MvPolynomial.coordVarIdeal K T₂ :=
        (hsup_mon'.pow (t - i + 1)).eq_coordVarIdeal_of_isAssociatedPrime
          (Ideal.ideal_associatedPrimes_eq_quotient ((s'.sup J) ^ (t - i + 1)) ▸ hq)
      have hT₁_sub : T₁ ⊆ U a :=
        (varSet_subset_monomialIdealSupport_of_mem_associatedPrimes (ha_mon.pow i) hp).trans
          ((monomialIdealSupport_pow_subset ha_mon).trans
            (hJ_supp a (Finset.mem_cons_self a s')))
      have hT₂_sub : T₂ ⊆ ⋃ b ∈ s', U b :=
        (varSet_subset_monomialIdealSupport_of_mem_associatedPrimes
          (hsup_mon'.pow (t - i + 1)) hq).trans
          ((monomialIdealSupport_pow_subset hsup_mon').trans hsup_supp')
      rw [hp_eq, hq_eq, ← MvPolynomial.coordVarIdeal_union] at hpq_eq
      have hunion_eq : T₁ ∪ T₂ = ⋃ b ∈ Finset.cons a s' has', C b := hcoord_inj hpq_eq
      have hCa_sub : C a ⊆ U a := hC a (Finset.mem_cons_self a s')
      have hCs'_sub : (⋃ b ∈ s', C b) ⊆ ⋃ b ∈ s', U b := Set.iUnion₂_mono hC'
      have hT₁_eq : T₁ = C a := by
        ext v
        constructor
        · intro hv
          have hv_un : v ∈ ⋃ b ∈ Finset.cons a s' has', C b := hunion_eq ▸ Or.inl hv
          obtain ⟨b, hb, hbv⟩ := Set.mem_iUnion₂.mp hv_un
          rcases Finset.mem_cons.mp hb with rfl | hbs'
          · exact hbv
          · exact False.elim (Set.disjoint_left.mp hdisj_U (hT₁_sub hv)
              (hCs'_sub (Set.mem_iUnion₂.mpr ⟨b, hbs', hbv⟩)))
        · intro hv
          have hv_un : v ∈ T₁ ∪ T₂ := hunion_eq.symm ▸
            Set.mem_iUnion₂.mpr ⟨a, Finset.mem_cons_self a s', hv⟩
          exact hv_un.resolve_right fun hv₂ ↦
            Set.disjoint_left.mp hdisj_U (hCa_sub hv) (hT₂_sub hv₂)
      have hT₂_eq : T₂ = ⋃ b ∈ s', C b := by
        ext v
        constructor
        · intro hv
          have hv_un : v ∈ ⋃ b ∈ Finset.cons a s' has', C b := hunion_eq ▸ Or.inr hv
          obtain ⟨b, hb, hbv⟩ := Set.mem_iUnion₂.mp hv_un
          rcases Finset.mem_cons.mp hb with rfl | hbs'
          · exact False.elim (Set.disjoint_left.mp hdisj_U (hCa_sub hbv) (hT₂_sub hv))
          · exact Set.mem_iUnion₂.mpr ⟨b, hbs', hbv⟩
        · intro hv
          obtain ⟨b, hbs', hbv⟩ := Set.mem_iUnion₂.mp hv
          have hv_un : v ∈ T₁ ∪ T₂ := hunion_eq.symm ▸
            Set.mem_iUnion₂.mpr ⟨b, Finset.mem_cons_of_mem hbs', hbv⟩
          exact hv_un.resolve_left fun hv₁ ↦
            Set.disjoint_left.mp hdisj_U (hT₁_sub hv₁) (hCs'_sub hv)
      rw [hp_eq, hT₁_eq] at hp
      rw [hq_eq, hT₂_eq] at hq
      obtain ⟨g, hg_mem, hg_sum⟩ :=
        (ih hU' hJ_mon' hJ_ne' hJ_supp' hC' (by omega : 1 ≤ t - i + 1)).mp hq
      refine ⟨Function.update g a i, ?_, ?_⟩
      · intro b hb
        rcases Finset.mem_cons.mp hb with rfl | hbs'
        · simpa using ⟨hi1, hp⟩
        · have hba : b ≠ a := fun heq ↦ has' (heq ▸ hbs')
          rw [Function.update_of_ne hba]
          exact hg_mem b hbs'
      · rw [Finset.sum_cons has', Function.update_self]
        have hsum_eq : ∑ b ∈ s', (Function.update g a i b - 1) = ∑ b ∈ s', (g b - 1) :=
          Finset.sum_congr rfl fun b hb ↦ by
            have hba : b ≠ a := fun heq ↦ has' (heq ▸ hb)
            rw [Function.update_of_ne hba]
        rw [hsum_eq]; omega
    · rintro ⟨f, hf_mem, hf_sum⟩
      have hfa := hf_mem a (Finset.mem_cons_self a s')
      rw [Finset.sum_cons has'] at hf_sum
      have hq_mem : MvPolynomial.coordVarIdeal K (⋃ b ∈ s', C b) ∈
          ((s'.sup J) ^ (t - f a + 1)).associatedPrimes :=
        (ih hU' hJ_mon' hJ_ne' hJ_supp' hC' (by omega : 1 ≤ t - f a + 1)).mpr
          ⟨f, fun b hb ↦ hf_mem b (Finset.mem_cons_of_mem hb), by omega⟩
      refine Set.mem_iUnion₂.mpr ⟨f a, Finset.mem_Icc.mpr ⟨hfa.1, by omega⟩,
        MvPolynomial.coordVarIdeal K (C a), hfa.2,
        MvPolynomial.coordVarIdeal K (⋃ b ∈ s', C b), hq_mem, ?_⟩
      rw [← MvPolynomial.coordVarIdeal_union]
      congr 1; simp

/-- Monomial ideal `(X_0^4, X_0^3 X_1, X_0 X_1^3, X_1^4, X_0^2 X_1^2 X_2)` on `Fin 3` whose
associated primes fail persistence (`(X_0, X_1, X_2) ∈ Ass(J) \ Ass(J^2)`), witnessing that
`I ≠ ⊥` and `J ≠ ⊥` are necessary in `associatedPrimes_sup_pow`. -/
noncomputable def nonPersistIdeal (K : Type*) [CommSemiring K] :
    Ideal (MvPolynomial (Fin 3) K) :=
  Ideal.span {MvPolynomial.X 0 ^ 4, MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1,
    MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3, MvPolynomial.X 1 ^ 4,
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2}

/-- Definitional unfolding of `nonPersistIdeal`. -/
theorem nonPersistIdeal_def (K : Type*) [CommSemiring K] :
    nonPersistIdeal K =
      Ideal.span {MvPolynomial.X (0 : Fin 3) ^ 4, MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1,
        MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3, MvPolynomial.X 1 ^ 4,
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2} := by
  rfl

private noncomputable def nonPersistExponents : Set (Fin 3 →₀ ℕ) :=
  {Finsupp.single 0 4, Finsupp.single 0 3 + Finsupp.single 1 1,
    Finsupp.single 0 1 + Finsupp.single 1 3, Finsupp.single 1 4,
    Finsupp.single 0 2 + Finsupp.single 1 2 + Finsupp.single 2 1}

private lemma nonPersistIdeal_eq_span_monomial (K : Type*) [CommSemiring K] :
    nonPersistIdeal K =
      Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
        nonPersistExponents) := by
  have hm₁ : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ 4 =
      MvPolynomial.monomial (Finsupp.single 0 4) 1 := MvPolynomial.X_pow_eq_monomial
  have hm₂ : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ 3 * MvPolynomial.X 1 =
      MvPolynomial.monomial (Finsupp.single 0 3 + Finsupp.single 1 1) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hm₃ : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) K) * MvPolynomial.X 1 ^ 3 =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 3) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  have hm₄ : (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) K) ^ 4 =
      MvPolynomial.monomial (Finsupp.single 1 4) 1 := MvPolynomial.X_pow_eq_monomial
  have hm₅ : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ 2 * MvPolynomial.X 1 ^ 2 *
        MvPolynomial.X 2 =
      MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 2 + Finsupp.single 2 1) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul]
  rw [nonPersistIdeal_def, nonPersistExponents]
  congr 1; ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, hm₁, hm₂, hm₃, hm₄, hm₅]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
  · rintro ⟨_, (rfl | rfl | rfl | rfl | rfl), rfl⟩ <;> simp

/-- `nonPersistIdeal K` is a monomial ideal. -/
theorem isMonomialIdeal_nonPersistIdeal (K : Type*) [CommSemiring K] :
    MvPolynomial.IsMonomialIdeal (nonPersistIdeal K) :=
  nonPersistIdeal_eq_span_monomial K ▸ MvPolynomial.isMonomialIdeal_span_monomial_image _

/-- **Counterexample to unguarded `I = ⊥` in `\label{associated-primes}`.** Over any field `K` on
`MvPolynomial (Fin 3) K`, `I = ⊥` and `J = nonPersistIdeal K` are monomial ideals with disjoint
supports (`monomialIdealSupport ⊥ = ∅`), `⊥ ∈ (⊥ ^ 2).associatedPrimes`, and
`idealOfVars (Fin 3) K ∈ (nonPersistIdeal K ^ 1).associatedPrimes`, so `⊥ ⊔ idealOfVars (Fin 3) K =
idealOfVars (Fin 3) K` lies in the `i = 2` summand of the `t = 2` union, whereas
`idealOfVars (Fin 3) K ∉ ((⊥ ⊔ nonPersistIdeal K) ^ 2).associatedPrimes`. -/
theorem counterexample_associatedPrimes_sup_pow_bot (K : Type*) [Field K] :
    MvPolynomial.IsMonomialIdeal (⊥ : Ideal (MvPolynomial (Fin 3) K)) ∧
      MvPolynomial.IsMonomialIdeal (nonPersistIdeal K) ∧
      Disjoint (monomialIdealSupport (⊥ : Ideal (MvPolynomial (Fin 3) K)))
        (monomialIdealSupport (nonPersistIdeal K)) ∧
      MvPolynomial.idealOfVars (Fin 3) K ∈ (nonPersistIdeal K ^ 1).associatedPrimes ∧
      (⊥ : Ideal (MvPolynomial (Fin 3) K)) ∈
        ((⊥ : Ideal (MvPolynomial (Fin 3) K)) ^ 2).associatedPrimes ∧
      MvPolynomial.idealOfVars (Fin 3) K ∉
        (((⊥ : Ideal (MvPolynomial (Fin 3) K)) ⊔ nonPersistIdeal K) ^ 2).associatedPrimes := by
  classical
  refine ⟨MvPolynomial.isMonomialIdeal_bot, isMonomialIdeal_nonPersistIdeal K,
    by simp, ?_, ?_, ?_⟩
  · rw [pow_one, ← MvPolynomial.coordVarIdeal_univ,
      (isMonomialIdeal_nonPersistIdeal K).mem_associatedPrimes_iff_exists_monomial_colon,
      MvPolynomial.coordVarIdeal_univ]
    let γ : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2
    refine ⟨γ, ?_⟩
    have hL := (isMonomialIdeal_nonPersistIdeal K).isMonomialIdeal_colon_singleton_monomial γ
    have hR : MvPolynomial.IsMonomialIdeal (MvPolynomial.idealOfVars (Fin 3) K) :=
      MvPolynomial.coordVarIdeal_univ K (ι := Fin 3) ▸
        MvPolynomial.isMonomialIdeal_coordVarIdeal K Set.univ
    refine (hL.ext_iff hR).mpr fun δ ↦ ?_
    rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.monomial_mul_monomial, one_mul,
      nonPersistIdeal_eq_span_monomial K, MvPolynomial.mem_ideal_span_monomial_image,
      ← MvPolynomial.coordVarIdeal_univ, MvPolynomial.mem_coordVarIdeal_iff]
    have hsupp₁ : (MvPolynomial.monomial (δ + γ) (1 : K)).support = {δ + γ} := by
      rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
    have hsupp₂ : (MvPolynomial.monomial δ (1 : K)).support = {δ} := by
      rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
    rw [hsupp₁, hsupp₂]
    simp only [Finset.mem_singleton, forall_eq, Set.mem_univ, true_and, nonPersistExponents,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨α, (rfl | rfl | rfl | rfl | rfl), hle⟩
      · refine ⟨0, ?_⟩
        have h0 : 4 ≤ δ 0 + 2 := by
          have := hle 0
          simpa [γ, Finsupp.add_apply] using this
        omega
      · refine ⟨0, ?_⟩
        have h0 : 3 ≤ δ 0 + 2 := by
          have := hle 0
          simpa [γ, Finsupp.add_apply] using this
        omega
      · refine ⟨1, ?_⟩
        have h1 : 3 ≤ δ 1 + 2 := by
          have := hle 1
          simpa [γ, Finsupp.add_apply] using this
        omega
      · refine ⟨1, ?_⟩
        have h1 : 4 ≤ δ 1 + 2 := by
          have := hle 1
          simpa [γ, Finsupp.add_apply] using this
        omega
      · refine ⟨2, ?_⟩
        have h2 : 1 ≤ δ 2 := by
          have := hle 2
          simpa [γ, Finsupp.add_apply] using this
        omega
    · rintro ⟨i, hi⟩
      fin_cases i
      · refine ⟨Finsupp.single (0 : Fin 3) 3 + Finsupp.single (1 : Fin 3) 1,
          Or.inr (Or.inl rfl), fun j ↦ ?_⟩
        fin_cases j
        · have h0 : δ 0 ≠ 0 := by simpa using hi
          have h30 : (Finsupp.single (0 : Fin 3) 3 : Fin 3 →₀ ℕ) 0 = 3 := Finsupp.single_eq_same
          have h31 : (Finsupp.single (1 : Fin 3) 1 : Fin 3 →₀ ℕ) 0 = 0 :=
            Finsupp.single_eq_of_ne (by decide)
          have g20 : (Finsupp.single (0 : Fin 3) 2 : Fin 3 →₀ ℕ) 0 = 2 := Finsupp.single_eq_same
          have g21 : (Finsupp.single (1 : Fin 3) 2 : Fin 3 →₀ ℕ) 0 = 0 :=
            Finsupp.single_eq_of_ne (by decide)
          have h1_eq :
              (Finsupp.single (0 : Fin 3) 3 + Finsupp.single (1 : Fin 3) 1 : Fin 3 →₀ ℕ) 0 = 3 := by
            rw [Finsupp.add_apply, h30, h31]
          have h2_eq : (δ + γ) 0 = δ 0 + 2 := by
            rw [Finsupp.add_apply, Finsupp.add_apply, g20, g21]
          change (Finsupp.single (0 : Fin 3) 3 + Finsupp.single (1 : Fin 3) 1 : Fin 3 →₀ ℕ) 0 ≤
            (δ + γ) 0
          omega
        · have h10 : (Finsupp.single (0 : Fin 3) 3 : Fin 3 →₀ ℕ) 1 = 0 :=
            Finsupp.single_eq_of_ne (by decide)
          have h11 : (Finsupp.single (1 : Fin 3) 1 : Fin 3 →₀ ℕ) 1 = 1 :=
            Finsupp.single_eq_same
          have g10 : (Finsupp.single (0 : Fin 3) 2 : Fin 3 →₀ ℕ) 1 = 0 :=
            Finsupp.single_eq_of_ne (by decide)
          have g11 : (Finsupp.single (1 : Fin 3) 2 : Fin 3 →₀ ℕ) 1 = 2 :=
            Finsupp.single_eq_same
          have h1_eq :
              (Finsupp.single (0 : Fin 3) 3 + Finsupp.single (1 : Fin 3) 1 : Fin 3 →₀ ℕ) 1 = 1 := by
            rw [Finsupp.add_apply, h10, h11]
          have h2_eq : (δ + γ) 1 = δ 1 + 2 := by
            rw [Finsupp.add_apply, Finsupp.add_apply, g10, g11]
          change (Finsupp.single (0 : Fin 3) 3 + Finsupp.single (1 : Fin 3) 1 : Fin 3 →₀ ℕ) 1 ≤
            (δ + γ) 1
          omega
        · simp
      · refine ⟨Finsupp.single (0 : Fin 3) 1 + Finsupp.single (1 : Fin 3) 3,
          Or.inr (Or.inr (Or.inl rfl)), fun j ↦ ?_⟩
        fin_cases j
        · have h00 : (Finsupp.single (0 : Fin 3) 1 : Fin 3 →₀ ℕ) 0 = 1 :=
            Finsupp.single_eq_same
          have h01 : (Finsupp.single (1 : Fin 3) 3 : Fin 3 →₀ ℕ) 0 = 0 :=
            Finsupp.single_eq_of_ne (by decide)
          have g00 : (Finsupp.single (0 : Fin 3) 2 : Fin 3 →₀ ℕ) 0 = 2 :=
            Finsupp.single_eq_same
          have g01 : (Finsupp.single (1 : Fin 3) 2 : Fin 3 →₀ ℕ) 0 = 0 :=
            Finsupp.single_eq_of_ne (by decide)
          have h1_eq :
              (Finsupp.single (0 : Fin 3) 1 + Finsupp.single (1 : Fin 3) 3 : Fin 3 →₀ ℕ) 0 = 1 := by
            rw [Finsupp.add_apply, h00, h01]
          have h2_eq : (δ + γ) 0 = δ 0 + 2 := by
            rw [Finsupp.add_apply, Finsupp.add_apply, g00, g01]
          change (Finsupp.single (0 : Fin 3) 1 + Finsupp.single (1 : Fin 3) 3 : Fin 3 →₀ ℕ) 0 ≤
            (δ + γ) 0
          omega
        · have h1 : δ 1 ≠ 0 := by simpa using hi
          have h10 : (Finsupp.single (0 : Fin 3) 1 : Fin 3 →₀ ℕ) 1 = 0 :=
            Finsupp.single_eq_of_ne (by decide)
          have h11 : (Finsupp.single (1 : Fin 3) 3 : Fin 3 →₀ ℕ) 1 = 3 := Finsupp.single_eq_same
          have g10 : (Finsupp.single (0 : Fin 3) 2 : Fin 3 →₀ ℕ) 1 = 0 :=
            Finsupp.single_eq_of_ne (by decide)
          have g11 : (Finsupp.single (1 : Fin 3) 2 : Fin 3 →₀ ℕ) 1 = 2 := Finsupp.single_eq_same
          have h1_eq :
              (Finsupp.single (0 : Fin 3) 1 + Finsupp.single (1 : Fin 3) 3 : Fin 3 →₀ ℕ) 1 = 3 := by
            rw [Finsupp.add_apply, h10, h11]
          have h2_eq : (δ + γ) 1 = δ 1 + 2 := by
            rw [Finsupp.add_apply, Finsupp.add_apply, g10, g11]
          change (Finsupp.single (0 : Fin 3) 1 + Finsupp.single (1 : Fin 3) 3 : Fin 3 →₀ ℕ) 1 ≤
            (δ + γ) 1
          omega
        · simp
      · refine ⟨Finsupp.single (0 : Fin 3) 2 + Finsupp.single (1 : Fin 3) 2 +
            Finsupp.single (2 : Fin 3) 1,
          Or.inr (Or.inr (Or.inr (Or.inr rfl))), fun j ↦ ?_⟩
        fin_cases j
        · simp [γ]
        · simp [γ]
        · have h2 : δ 2 ≠ 0 := by simpa using hi
          have h20 : (Finsupp.single (0 : Fin 3) 2 : Fin 3 →₀ ℕ) 2 = 0 :=
            Finsupp.single_eq_of_ne (by decide)
          have h21 : (Finsupp.single (1 : Fin 3) 2 : Fin 3 →₀ ℕ) 2 = 0 :=
            Finsupp.single_eq_of_ne (by decide)
          have h22 : (Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 2 = 1 :=
            Finsupp.single_eq_same
          have h1_eq :
              (Finsupp.single (0 : Fin 3) 2 + Finsupp.single (1 : Fin 3) 2 +
                Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 2 = 1 := by
            rw [Finsupp.add_apply, Finsupp.add_apply, h20, h21, h22]
          have h2_eq : (δ + γ) 2 = δ 2 := by
            rw [Finsupp.add_apply, Finsupp.add_apply, h20, h21, add_zero, add_zero]
          change (Finsupp.single (0 : Fin 3) 2 + Finsupp.single (1 : Fin 3) 2 +
            Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 2 ≤ (δ + γ) 2
          omega
  · rw [pow_two, Ideal.bot_mul, Submodule.AssociatePrimes.mem_iff,
      Submodule.isAssociatedPrime_def]
    have hbot_prime : (⊥ : Ideal (MvPolynomial (Fin 3) K)).IsPrime :=
      Ideal.isPrime_iff.mpr ⟨bot_ne_top, fun {a b} hab ↦ by
        rw [Ideal.mem_bot, mul_eq_zero] at hab; simpa [Ideal.mem_bot] using hab⟩
    refine ⟨hbot_prime, 1, ?_⟩
    have hcol : (⊥ : Ideal (MvPolynomial (Fin 3) K)).colon {1} = ⊥ := by
      ext r; simp [Submodule.mem_colon_singleton]
    rw [hcol, hbot_prime.radical]
  · rw [bot_sup_eq]
    intro hmem
    have hv_sub := varSet_subset_monomialIdealSupport_of_mem_associatedPrimes
      ((isMonomialIdeal_nonPersistIdeal K).pow 2) hmem
    have h2_mem : (2 : Fin 3) ∈
        {v : Fin 3 | MvPolynomial.X v ∈ MvPolynomial.idealOfVars (Fin 3) K} := by
      rw [Set.mem_ofPred_eq, ← MvPolynomial.coordVarIdeal_univ]
      exact (mem_coordVarIdeal_X_iff Set.univ 2).mpr (Set.mem_univ 2)
    obtain ⟨β, hβmin, hβ2⟩ := mem_monomialIdealSupport_iff.mp (hv_sub h2_mem)
    have hdeg_ge8 : β 0 + β 1 ≥ 8 := by
      obtain ⟨f, hf, hfle⟩ :=
        (isMonomialIdeal_nonPersistIdeal K).mem_monomialUpperSet_pow_iff.mp hβmin.prop
      have hdeg4 (j : Fin 2) : 4 ≤ f j 0 + f j 1 := by
        have hfj := hf j
        rw [MvPolynomial.mem_monomialUpperSet_iff, nonPersistIdeal_eq_span_monomial K,
          MvPolynomial.mem_ideal_span_monomial_image] at hfj
        have hs : f j ∈ (MvPolynomial.monomial (f j) (1 : K)).support := by
          rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton]
        obtain ⟨α, hα, hαle⟩ := hfj (f j) hs
        have h0 := hαle 0; have h1 := hαle 1
        rcases hα with rfl | rfl | rfl | rfl | rfl <;> simp at h0 h1 <;> omega
      have h0 := hfle 0; have h1 := hfle 1
      have hd0 := hdeg4 0; have hd1 := hdeg4 1
      rw [Fin.sum_univ_two, Finsupp.add_apply] at h0 h1
      omega
    let β' : Fin 3 →₀ ℕ := Finsupp.single 0 (β 0) + Finsupp.single 1 (β 1)
    have hβ'_mem : β' ∈ MvPolynomial.monomialUpperSet (nonPersistIdeal K ^ 2) := by
      have hex_ab : ∃ a b : Fin 3 →₀ ℕ,
          a ∈ nonPersistExponents ∧ b ∈ nonPersistExponents ∧ a + b ≤ β' := by
        by_cases h0_ge4 : 4 ≤ β 0
        · by_cases h1_ge4 : 4 ≤ β 1
          · refine ⟨Finsupp.single 0 4, Finsupp.single 1 4, Or.inl rfl,
              Or.inr (Or.inr (Or.inr (Or.inl rfl))), fun j ↦ ?_⟩
            fin_cases j <;> simp [β'] <;> omega
          · by_cases h1_eq0 : β 1 = 0
            · refine ⟨Finsupp.single 0 4, Finsupp.single 0 4, Or.inl rfl, Or.inl rfl, fun j ↦ ?_⟩
              fin_cases j <;> simp [β']; omega
            · by_cases h1_eq1 : β 1 = 1
              · refine ⟨Finsupp.single 0 4, Finsupp.single 0 3 + Finsupp.single 1 1, Or.inl rfl,
                  Or.inr (Or.inl rfl), fun j ↦ ?_⟩
                fin_cases j <;> simp [β'] <;> omega
              · by_cases h1_eq2 : β 1 = 2
                · refine ⟨Finsupp.single 0 3 + Finsupp.single 1 1,
                    Finsupp.single 0 3 + Finsupp.single 1 1, Or.inr (Or.inl rfl),
                    Or.inr (Or.inl rfl), fun j ↦ ?_⟩
                  fin_cases j <;> simp [β'] <;> omega
                · refine ⟨Finsupp.single 0 4, Finsupp.single 0 1 + Finsupp.single 1 3, Or.inl rfl,
                    Or.inr (Or.inr (Or.inl rfl)), fun j ↦ ?_⟩
                  fin_cases j <;> simp [β'] <;> omega
        · by_cases h0_eq0 : β 0 = 0
          · refine ⟨Finsupp.single 1 4, Finsupp.single 1 4,
              Or.inr (Or.inr (Or.inr (Or.inl rfl))),
              Or.inr (Or.inr (Or.inr (Or.inl rfl))), fun j ↦ ?_⟩
            fin_cases j <;> simp [β']; omega
          · by_cases h0_eq1 : β 0 = 1
            · refine ⟨Finsupp.single 0 1 + Finsupp.single 1 3, Finsupp.single 1 4,
                Or.inr (Or.inr (Or.inl rfl)),
                Or.inr (Or.inr (Or.inr (Or.inl rfl))), fun j ↦ ?_⟩
              fin_cases j <;> simp [β'] <;> omega
            · by_cases h0_eq2 : β 0 = 2
              · refine ⟨Finsupp.single 0 1 + Finsupp.single 1 3,
                  Finsupp.single 0 1 + Finsupp.single 1 3,
                  Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inl rfl)), fun j ↦ ?_⟩
                fin_cases j <;> simp [β'] <;> omega
              · refine ⟨Finsupp.single 0 3 + Finsupp.single 1 1, Finsupp.single 1 4,
                  Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr (Or.inl rfl))), fun j ↦ ?_⟩
                fin_cases j <;> simp [β'] <;> omega
      obtain ⟨a, b, ha, hb, hable⟩ := hex_ab
      rw [(isMonomialIdeal_nonPersistIdeal K).mem_monomialUpperSet_pow_iff]
      refine ⟨![a, b], fun j ↦ ?_, ?_⟩
      · rw [MvPolynomial.mem_monomialUpperSet_iff, nonPersistIdeal_eq_span_monomial K]
        fin_cases j
        · exact Ideal.subset_span ⟨a, ha, rfl⟩
        · exact Ideal.subset_span ⟨b, hb, rfl⟩
      · simpa [Fin.sum_univ_two] using hable
    have hβ'_le : β' ≤ β := fun j ↦ by fin_cases j <;> simp [β']
    have hβ'_eq : β' = β := hβmin.eq_of_le hβ'_mem hβ'_le
    have hβ'2 : β' 2 = 0 := by simp [β']
    exact hβ2 (hβ'_eq ▸ hβ'2)

end DisjointSupportPowerSum

end Papers.arxiv_2509_04774

end
