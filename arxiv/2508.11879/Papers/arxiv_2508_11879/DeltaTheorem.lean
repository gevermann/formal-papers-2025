module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugh Dennin, "Derivatives of padded
   Schubert polynomials through pipe dreams", arXiv:2508.11879,
   https://arxiv.org/abs/2508.11879. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11879.PhiInverse

/-!
# The $\Delta$ Identity and $\mathfrak{sl}_2$-Subrepresentation

Formalizes Theorem `thm:delta pi` (Gaetz–Tung 2021) for $\pi$-padded Schubert polynomials, its
longest-permutation special case (Gaetz–Gao 2020), and invariance together with the
$\mathfrak{sl}_2$-subrepresentation property of the $\pi$-padded Schubert span
(`1_introduction.tex`). Concrete figure witnesses and the literal-condition counterexample
`phiStepLiteral_counterexample` (`4_delta_bijection.tex:253`) live in `DeltaWitnesses.lean`.

## Main declarations

- `deltaOp_pipeDreamPaddedWeight`, `leftBruhatCoversUnder`, `mem_leftBruhatCoversUnder_iff`.
- `delta_paddedSchubert` (`thm:delta pi`),
  `delta_paddedSchubert_longestPerm` (`1_introduction.tex`).
- `paddedSchubertSpan`, `linearIndependent_paddedSchubert`, `deltaOp_mem_paddedSchubertSpan`,
  `nablaOp_mem_paddedSchubertSpan`, `hOp_mem_paddedSchubertSpan`,
  `isSl2Triple_paddedSchubertSpan` (`1_introduction.tex:56`).

## Source correspondence

Corresponds to `1_introduction.tex` (`thm:delta pi` and lines
34–58) and `4_delta_bijection.tex` (proof of `thm:delta pi`).

## Formalization Notes

None (the literal-condition counterexample `phiStepLiteral_counterexample` for
`4_delta_bijection.tex:253` is proved in `DeltaWitnesses.lean`).
-/

public section

namespace Papers.arxiv_2508_11879

open Combinatorics.DoubleSchubert

section DeltaTheorem

private lemma deltaDeriv_X_inl (R : Type*) [CommRing R] (i : ℕ) :
    deltaDeriv R (MvPolynomial.X (Sum.inl i)) = 0 := by
  simp [deltaDeriv_def]

private lemma deltaDeriv_X_inr (R : Type*) [CommRing R] (i : ℕ) :
    deltaDeriv R (MvPolynomial.X (Sum.inr i)) = MvPolynomial.X (Sum.inl i) := by
  simp [deltaDeriv_def]

private lemma deltaDeriv_prod_inl (R : Type*) [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) :
    deltaDeriv R (∏ p ∈ s, (MvPolynomial.X (Sum.inl (f p)) : MvPolynomial (ℕ ⊕ ℕ) R)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, deltaDeriv_X_inl, smul_zero, smul_zero,
      add_zero]

private lemma deltaDeriv_prod_inr (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ) :
    deltaDeriv R (∏ p ∈ s, (MvPolynomial.X (Sum.inr (f p)) : MvPolynomial (ℕ ⊕ ℕ) R)) =
      ∑ p ∈ s,
        (∏ q ∈ s.erase p, MvPolynomial.X (Sum.inr (f q))) * MvPolynomial.X (Sum.inl (f p)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, deltaDeriv_X_inr, smul_eq_mul, smul_eq_mul,
      Finset.mul_sum, Finset.sum_insert ha, Finset.erase_insert ha, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpa : a ≠ p := fun h ↦ ha (h ▸ hp)
    have ha_not : a ∉ s.erase p := fun h ↦ ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hpa, Finset.prod_insert ha_not]
    ring

private lemma deltaOp_pipeDreamPaddedWeight_int {n : ℕ} {π : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) {D : PipeDream n} (hred : D.IsReduced)
    (hwπ : LeftWeakLE D.wirePerm π) :
    deltaOp ℤ (pipeDreamPaddedWeight ℤ π D) =
      ∑ p ∈ (dominatedPositions D π).filter (fun p ↦ ¬ isCross D p),
        pipeDreamPaddedWeight ℤ π (phiMap π (D, p)) := by
  classical
  rw [pipeDreamPaddedWeight_def, deltaOp_def, Derivation.coeFn_coe, Derivation.leibniz,
    deltaDeriv_prod_inl, smul_zero, add_zero, smul_eq_mul, deltaDeriv_prod_inr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hmem_dp : (D, p) ∈ deltaPDPairs n π D.wirePerm := by
    obtain ⟨hdom, hbump⟩ := Finset.mem_filter.mp hp
    exact (mem_deltaPDPairs_iff_of_mem hπn).mpr
      ⟨mem_reducedPipeDreams_iff.mpr ⟨hred, rfl⟩,
        (mem_dominatedPositions_iff_of_mem hπn).mp hdom, hbump⟩
  have hx_ne : (MvPolynomial.X (Sum.inr p.1) : MvPolynomial (ℕ ⊕ ℕ) ℤ) ≠ 0 :=
    MvPolynomial.X_ne_zero _
  refine mul_left_cancel₀ hx_ne ?_
  have hmul : (MvPolynomial.X (Sum.inr p.1) : MvPolynomial (ℕ ⊕ ℕ) ℤ) *
      ((∏ q ∈ crossCoords D, MvPolynomial.X (Sum.inl q.1)) *
        ((∏ q ∈ ((dominatedPositions D π).filter fun p ↦ ¬ isCross D p).erase p,
          MvPolynomial.X (Sum.inr q.1)) * MvPolynomial.X (Sum.inl p.1))) =
      MvPolynomial.X (Sum.inl p.1) * pipeDreamPaddedWeight ℤ π D := by
    rw [pipeDreamPaddedWeight_def]
    calc (MvPolynomial.X (Sum.inr p.1) : MvPolynomial (ℕ ⊕ ℕ) ℤ) *
          ((∏ q ∈ crossCoords D, MvPolynomial.X (Sum.inl q.1)) *
            ((∏ q ∈ ((dominatedPositions D π).filter fun p ↦ ¬ isCross D p).erase p,
              MvPolynomial.X (Sum.inr q.1)) * MvPolynomial.X (Sum.inl p.1)))
        = MvPolynomial.X (Sum.inl p.1) * ((∏ q ∈ crossCoords D, MvPolynomial.X (Sum.inl q.1)) *
            (MvPolynomial.X (Sum.inr p.1) *
              ∏ q ∈ ((dominatedPositions D π).filter fun p ↦ ¬ isCross D p).erase p,
                MvPolynomial.X (Sum.inr q.1))) := by ring
      _ = MvPolynomial.X (Sum.inl p.1) * ((∏ q ∈ crossCoords D, MvPolynomial.X (Sum.inl q.1)) *
            ∏ q ∈ (dominatedPositions D π).filter fun p ↦ ¬ isCross D p,
              MvPolynomial.X (Sum.inr q.1)) := by
          rw [Finset.mul_prod_erase ((dominatedPositions D π).filter fun p ↦ ¬ isCross D p)
            (fun q ↦ (MvPolynomial.X (Sum.inr q.1) : MvPolynomial (ℕ ⊕ ℕ) ℤ)) hp]
  exact hmul.trans (phiMap_paddedWeight_eq ℤ hπ hπn hwπ hmem_dp).symm

private lemma map_deltaOp {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : MvPolynomial (ℕ ⊕ ℕ) R) :
    MvPolynomial.map φ (deltaOp R f) = deltaOp S (MvPolynomial.map φ f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.map_C, deltaOp_def, deltaOp_def, Derivation.coeFn_coe, Derivation.coeFn_coe,
      ← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap,
      Derivation.map_algebraMap, map_zero]
  | add f g ihf ihg =>
    rw [map_add (deltaOp R), map_add (MvPolynomial.map φ), ihf, ihg,
      ← map_add (deltaOp S), map_add (MvPolynomial.map φ)]
  | mul_X f x ih =>
    rw [deltaOp_def, deltaOp_def, Derivation.coeFn_coe, Derivation.coeFn_coe] at ih ⊢
    rw [map_mul (MvPolynomial.map φ), MvPolynomial.map_X, Derivation.leibniz,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      map_add (MvPolynomial.map φ), map_mul (MvPolynomial.map φ), map_mul (MvPolynomial.map φ),
      ih, MvPolynomial.map_X]
    rcases x with i | i <;> simp [deltaDeriv_X_inl, deltaDeriv_X_inr]

private lemma map_pipeDreamPaddedWeight {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (π : SymmInf) {n : ℕ} (D : PipeDream n) :
    MvPolynomial.map φ (pipeDreamPaddedWeight R π D) = pipeDreamPaddedWeight S π D := by
  simp [pipeDreamPaddedWeight_def, map_mul, map_prod]

private lemma map_padPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (π : SymmInf) (f : MvPolynomial ℕ R) :
    MvPolynomial.map φ (padPoly R π f) = padPoly S π (MvPolynomial.map φ f) := by
  have hsum : MvPolynomial.map φ f =
      ∑ m ∈ f.support, MvPolynomial.monomial m (φ (f.coeff m)) := by
    conv_lhs => rw [MvPolynomial.as_sum f]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ MvPolynomial.map_monomial φ m (f.coeff m)
  rw [hsum, padPoly_sum, padPoly_def, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [padPoly_monomial, MvPolynomial.map_monomial]

private lemma map_paddedSchubert {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (π w : SymmInf) :
    MvPolynomial.map φ (paddedSchubert R π w) = paddedSchubert S π w := by
  rw [paddedSchubert_def, paddedSchubert_def, map_padPoly, map_schubertPoly]

/-- Action of `deltaOp R` on a single `pipeDreamPaddedWeight R π D`. -/
theorem deltaOp_pipeDreamPaddedWeight (R : Type*) [CommRing R] {n : ℕ} {π : SymmInf}
    (hπ : IsDominant π) (hπn : π ∈ symmSubgroup n) {D : PipeDream n} (hred : D.IsReduced)
    (hwπ : LeftWeakLE D.wirePerm π) :
    deltaOp R (pipeDreamPaddedWeight R π D) =
      ∑ p ∈ (dominatedPositions D π).filter (fun p ↦ ¬ isCross D p),
        pipeDreamPaddedWeight R π (phiMap π (D, p)) := by
  have h := congrArg (MvPolynomial.map (Int.castRingHom R))
    (deltaOp_pipeDreamPaddedWeight_int hπ hπn hred hwπ)
  rw [map_deltaOp, map_pipeDreamPaddedWeight, map_sum] at h
  rw [h]
  exact Finset.sum_congr rfl fun p _ ↦ map_pipeDreamPaddedWeight (Int.castRingHom R) π _

/-- Finite set of permutations `v` satisfying `LeftBruhatCoverUnder π w v` (`w ⋖_π v`). -/
noncomputable def leftBruhatCoversUnder (n : ℕ) (π w : SymmInf) : Finset SymmInf :=
  @Finset.image _ _ (Classical.decEq _) PipeDream.wirePerm (coversTarget n π w)

theorem leftBruhatCoversUnder_def (n : ℕ) (π w : SymmInf) :
    leftBruhatCoversUnder n π w =
      @Finset.image _ _ (Classical.decEq _) PipeDream.wirePerm (coversTarget n π w) := by
  rw [leftBruhatCoversUnder]

@[simp, grind =]
theorem mem_leftBruhatCoversUnder_iff {n : ℕ} {π w v : SymmInf} (hπn : π ∈ symmSubgroup n) :
    v ∈ leftBruhatCoversUnder n π w ↔ LeftBruhatCoverUnder π w v := by
  classical
  simp only [leftBruhatCoversUnder_def, Finset.mem_image, mem_coversTarget_iff]
  constructor
  · rintro ⟨Q, ⟨_, hcov⟩, rfl⟩
    exact hcov
  · intro hcov
    have hv : v ∈ symmSubgroup n :=
      LeftWeakLE.mem_symmSubgroup hπn ((leftBruhatCoverUnder_def _ _ _).mp hcov).2
    have hne : (reducedPipeDreams n v).Nonempty := by
      by_contra h
      have h0 : schubertPoly ℤ v = 0 := by
        rw [schubertPoly_eq_sum_reducedPipeDreams hv, Finset.not_nonempty_iff_eq_empty.mp h,
          Finset.sum_empty]
      exact schubertPoly_ne_zero v h0
    obtain ⟨Q, hQ⟩ := hne
    rcases mem_reducedPipeDreams_iff.mp hQ with ⟨hred, hw⟩
    exact ⟨Q, ⟨hred, hw ▸ hcov⟩, hw⟩

private lemma deltaPDPairs_eq_biUnion (n : ℕ) (π w : SymmInf) :
    deltaPDPairs n π w =
      (reducedPipeDreams n w).biUnion fun D ↦
        ((dominatedPositions D π).filter fun p ↦ ¬ isCross D p).image (D, ·) := by
  classical
  ext ⟨D, p⟩
  simp only [mem_deltaPDPairs_iff, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨hD, hdom, hbump⟩; exact ⟨D, hD, p, ⟨hdom, hbump⟩, rfl⟩
  · rintro ⟨D', hD', p', ⟨hdom, hbump⟩, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨hD', hdom, hbump⟩

private lemma delta_paddedSchubert_int {n : ℕ} {π w : SymmInf} (hπ : IsDominant π)
    (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE w π) :
    deltaOp ℤ (paddedSchubert ℤ π w) =
      ∑ v ∈ leftBruhatCoversUnder n π w,
        let ab := bruhatCoverPair w v
        (1 + (coverSetA w ab.1 ab.2).card + (coverSetB π w ab.1 ab.2).card) •
          paddedSchubert ℤ π v := by
  classical
  have hw : w ∈ symmSubgroup n := LeftWeakLE.mem_symmSubgroup hπn hwπ
  rw [paddedSchubert_eq_sum_reducedPipeDreams ℤ hπ hπn hwπ, map_sum]
  have hsum_d : (∑ D ∈ reducedPipeDreams n w, deltaOp ℤ (pipeDreamPaddedWeight ℤ π D)) =
      ∑ x ∈ deltaPDPairs n π w, pipeDreamPaddedWeight ℤ π (phiMap π x) := by
    have hterm : ∀ D ∈ reducedPipeDreams n w,
        deltaOp ℤ (pipeDreamPaddedWeight ℤ π D) =
          ∑ p ∈ (dominatedPositions D π).filter (fun p ↦ ¬ isCross D p),
            pipeDreamPaddedWeight ℤ π (phiMap π (D, p)) := fun D hD ↦ by
      rcases mem_reducedPipeDreams_iff.mp hD with ⟨hred, hperm⟩
      exact deltaOp_pipeDreamPaddedWeight ℤ hπ hπn hred (hperm ▸ hwπ)
    rw [Finset.sum_congr rfl hterm, deltaPDPairs_eq_biUnion, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun D _ ↦ ?_
      symm
      exact Finset.sum_image fun p _ q _ heq ↦ congrArg Prod.snd heq
    · intro D₁ _ D₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨D, p⟩ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, hD1⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hD2⟩
      exact hne ((congrArg Prod.fst hD1).trans (congrArg Prod.fst hD2).symm)
  rw [hsum_d]
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun x hx ↦ phiMap_mem_coversTarget hπ hπn hwπ hx)]
  have hfib_Q : ∀ Q ∈ coversTarget n π w,
      (∑ x ∈ (deltaPDPairs n π w).filter (fun x ↦ phiMap π x = Q),
        pipeDreamPaddedWeight ℤ π (phiMap π x)) =
      (1 + (coverSetA w (bruhatCoverPair w Q.wirePerm).1 (bruhatCoverPair w Q.wirePerm).2).card +
        (coverSetB π w (bruhatCoverPair w Q.wirePerm).1 (bruhatCoverPair w Q.wirePerm).2).card) •
          pipeDreamPaddedWeight ℤ π Q := by
    intro Q hQ
    have hcongr : (∑ x ∈ (deltaPDPairs n π w).filter (fun x ↦ phiMap π x = Q),
        pipeDreamPaddedWeight ℤ π (phiMap π x)) =
        ∑ _x ∈ (deltaPDPairs n π w).filter (fun x ↦ phiMap π x = Q),
          pipeDreamPaddedWeight ℤ π Q :=
      Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, card_filter_deltaPDPairs_phiMap_eq hπ hπn hwπ hQ]
  rw [Finset.sum_congr rfl hfib_Q]
  rw [← Finset.sum_fiberwise_of_maps_to (t := leftBruhatCoversUnder n π w)
    (fun Q hQ ↦ by
      rw [leftBruhatCoversUnder_def, @Finset.mem_image _ _ (Classical.decEq _)]
      exact ⟨Q, hQ, rfl⟩)]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hcov_v : LeftBruhatCoverUnder π w v := (mem_leftBruhatCoversUnder_iff hπn).mp hv
  have hfilt : (coversTarget n π w).filter (fun Q ↦ Q.wirePerm = v) = reducedPipeDreams n v := by
    ext Q
    simp only [Finset.mem_filter, mem_coversTarget_iff, mem_reducedPipeDreams_iff]
    constructor
    · rintro ⟨⟨hred, _⟩, hperm⟩; exact ⟨hred, hperm⟩
    · rintro ⟨hred, hperm⟩; exact ⟨⟨hred, hperm ▸ hcov_v⟩, hperm⟩
  have hcongr : (∑ Q ∈ (coversTarget n π w).filter (fun Q ↦ Q.wirePerm = v),
      (1 + (coverSetA w (bruhatCoverPair w Q.wirePerm).1 (bruhatCoverPair w Q.wirePerm).2).card +
        (coverSetB π w (bruhatCoverPair w Q.wirePerm).1 (bruhatCoverPair w Q.wirePerm).2).card) •
          pipeDreamPaddedWeight ℤ π Q) =
      ∑ Q ∈ reducedPipeDreams n v,
        (1 + (coverSetA w (bruhatCoverPair w v).1 (bruhatCoverPair w v).2).card +
          (coverSetB π w (bruhatCoverPair w v).1 (bruhatCoverPair w v).2).card) •
            pipeDreamPaddedWeight ℤ π Q := by
    rw [hfilt]
    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
    rw [(mem_reducedPipeDreams_iff.mp hQ).2]
  rw [hcongr, ← Finset.smul_sum,
    ← paddedSchubert_eq_sum_reducedPipeDreams ℤ hπ hπn
      ((leftBruhatCoverUnder_def _ _ _).mp hcov_v).2]

/-- Theorem (`thm:delta pi`, Gaetz–Tung 2021): for dominant `π ∈ symmSubgroup n` and `w ≤_L π`,
`deltaOp R (paddedSchubert R π w)` expands positively over left Bruhat covers `w ⋖_π v` with
coefficients `1 + |A(w, v)| + |B(w, v)|`. -/
theorem delta_paddedSchubert (R : Type*) [CommRing R] {n : ℕ} {π w : SymmInf}
    (hπ : IsDominant π) (hπn : π ∈ symmSubgroup n) (hwπ : LeftWeakLE w π) :
    deltaOp R (paddedSchubert R π w) =
      ∑ v ∈ leftBruhatCoversUnder n π w,
        let ab := bruhatCoverPair w v
        ((1 + (coverSetA w ab.1 ab.2).card + (coverSetB π w ab.1 ab.2).card : ℕ) : R) •
          paddedSchubert R π v := by
  have h := congrArg (MvPolynomial.map (Int.castRingHom R))
    (delta_paddedSchubert_int hπ hπn hwπ)
  rw [map_deltaOp, map_paddedSchubert, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only
  rw [map_nsmul, map_paddedSchubert, Nat.cast_smul_eq_nsmul]

private lemma coverSetB_longestPerm_eq_coverSetA {n a b : ℕ} {w : SymmInf}
    (hn : 0 < n) (hw : w ∈ symmSubgroup n) (hab : a < b) (hb : b < n) :
    coverSetB (longestPerm (n - 1)) w a b = coverSetA w a b := by
  ext k
  constructor
  · intro hk
    have hk_lt : k < n := lt_of_mem_coverSetB (by
      simpa [Nat.sub_add_cancel hn] using longestPerm_mem_symmSubgroup (n - 1)) hw hab
      (hab.trans hb) hk
    rcases (mem_coverSetB_iff hab).mp hk with ⟨hbk, h1, h2⟩
    have ha_lt : ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a < n :=
      apply_lt_of_mem_symmSubgroup (inv_mem hw) (hab.trans hb)
    have hb_lt : ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b < n :=
      apply_lt_of_mem_symmSubgroup (inv_mem hw) hb
    have hk_inv_lt : ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k < n :=
      apply_lt_of_mem_symmSubgroup (inv_mem hw) hk_lt
    rw [longestPerm_apply_of_le (show ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b ≤ n - 1 by omega),
      longestPerm_apply_of_le (show ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k ≤ n - 1 by omega)] at h1
    rw [longestPerm_apply_of_le (show ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k ≤ n - 1 by omega),
      longestPerm_apply_of_le (show ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a ≤ n - 1 by omega)] at h2
    exact mem_coverSetA_iff.mpr ⟨hbk, by omega, by omega⟩
  · intro hk
    have hk_lt : k < n := lt_of_mem_coverSetA hw hb hk
    rcases mem_coverSetA_iff.mp hk with ⟨hbk, h1, h2⟩
    have ha_lt : ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a < n :=
      apply_lt_of_mem_symmSubgroup (inv_mem hw) (hab.trans hb)
    have hb_lt : ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b < n :=
      apply_lt_of_mem_symmSubgroup (inv_mem hw) hb
    have hk_inv_lt : ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k < n :=
      apply_lt_of_mem_symmSubgroup (inv_mem hw) hk_lt
    refine (mem_coverSetB_iff hab).mpr ⟨hbk, ?_, ?_⟩
    · rw [longestPerm_apply_of_le (show ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b ≤ n - 1 by omega),
        longestPerm_apply_of_le (show ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k ≤ n - 1 by omega)]
      omega
    · rw [longestPerm_apply_of_le (show ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) k ≤ n - 1 by omega),
        longestPerm_apply_of_le (show ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a ≤ n - 1 by omega)]
      omega

/-- Gaetz–Gao (`1_introduction.tex:34`) specialization of Theorem `thm:delta pi` to the longest
permutation `π = longestPerm (n - 1)` of `S_n` (`0 < n`), where `B(w, t_{ab} w) = A(w, t_{ab} w)`.
-/
theorem delta_paddedSchubert_longestPerm (R : Type*) [CommRing R] {n : ℕ} (hn : 0 < n)
    {w : SymmInf} (hw : w ∈ symmSubgroup n) :
    deltaOp R (paddedSchubert R (longestPerm (n - 1)) w) =
      ∑ v ∈ leftBruhatCoversUnder n (longestPerm (n - 1)) w,
        let ab := bruhatCoverPair w v
        ((1 + 2 * (coverSetA w ab.1 ab.2).card : ℕ) : R) •
          paddedSchubert R (longestPerm (n - 1)) v := by
  have hπ : IsDominant (longestPerm (n - 1)) := isDominant_longestPerm (n - 1)
  have hπn : longestPerm (n - 1) ∈ symmSubgroup n := by
    simpa [Nat.sub_add_cancel hn] using longestPerm_mem_symmSubgroup (n - 1)
  have hwπ : LeftWeakLE w (longestPerm (n - 1)) := by
    rw [leftWeakLE_iff_inversionFinset_subset, inversionFinset_eq_filter_range hw,
      inversionFinset_eq_filter_range hπn]
    intro ⟨i, j⟩ hij
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij ⊢
    refine ⟨hij.1, hij.2.1, ?_⟩
    rw [longestPerm_apply_of_le (n := n - 1) (by omega),
      longestPerm_apply_of_le (n := n - 1) (by omega)]
    omega
  rw [delta_paddedSchubert R hπ hπn hwπ]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hcov := (mem_leftBruhatCoversUnder_iff hπn).mp hv
  have hv_mem : v ∈ symmSubgroup n :=
    LeftWeakLE.mem_symmSubgroup hπn ((leftBruhatCoverUnder_def _ _ _).mp hcov).2
  obtain ⟨hab, hv_eq, _⟩ := bruhatCoverPair_spec ((leftBruhatCoverUnder_def _ _ _).mp hcov).1
  have hb_lt : (bruhatCoverPair w v).2 < n := by
    by_contra! hbn
    set a := (bruhatCoverPair w v).1
    set b := (bruhatCoverPair w v).2
    have hva : (v : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a) = b := by
      rw [hv_eq, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]
      have hww : (w : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a) = a := by simp
      rw [hww, coe_swapPerm, Equiv.swap_apply_left]
    by_cases han : a < n
    · have h1 : ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a < n :=
        apply_lt_of_mem_symmSubgroup (inv_mem hw) han
      have h2 : (v : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a) < n :=
        apply_lt_of_mem_symmSubgroup hv_mem h1
      omega
    · have h1 : ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a = a := (inv_mem hw) a (not_lt.mp han)
      have h2 : (v : Equiv.Perm ℕ) a = a := hv_mem a (not_lt.mp han)
      rw [h1, h2] at hva
      omega
  dsimp only
  rw [coverSetB_longestPerm_eq_coverSetA hn hw hab hb_lt, two_mul, add_assoc]

end DeltaTheorem

section Sl2Subrepresentation

/-- Subspace spanned by the `π`-padded Schubert polynomials `paddedSchubert R π w` for
`w ≤_L π` (`1_introduction.tex:56`). -/
noncomputable def paddedSchubertSpan (R : Type*) [CommRing R] (π : SymmInf) :
    Submodule R (MvPolynomial (ℕ ⊕ ℕ) R) :=
  Submodule.span R {f : MvPolynomial (ℕ ⊕ ℕ) R | ∃ w : SymmInf,
    LeftWeakLE w π ∧ f = paddedSchubert R π w}

theorem paddedSchubert_mem_paddedSchubertSpan (R : Type*) [CommRing R] {π w : SymmInf}
    (hwπ : LeftWeakLE w π) : paddedSchubert R π w ∈ paddedSchubertSpan R π :=
  Submodule.subset_span ⟨w, hwπ, rfl⟩

theorem paddedSchubertSpan_le_paddedSubspace (R : Type*) [CommRing R] {π : SymmInf}
    (hπ : IsDominant π) : paddedSchubertSpan R π ≤ paddedSubspace R π :=
  Submodule.span_le.mpr fun _ ⟨_w, hwπ, heq⟩ ↦ heq ▸ paddedSchubert_mem_paddedSubspace hπ hwπ

/-- The family `{paddedSchubert R π w | w ≤_L π}` is `R`-linearly independent. -/
theorem linearIndependent_paddedSchubert (R : Type*) [CommRing R] (π : SymmInf) :
    LinearIndependent R (fun w : {w : SymmInf // LeftWeakLE w π} ↦
      paddedSchubert R π w.1) := by
  let ev : MvPolynomial (ℕ ⊕ ℕ) R →ₗ[R] MvPolynomial ℕ R :=
    (MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ ↦ (1 : MvPolynomial ℕ R)))).toLinearMap
  have hcomp : (ev ∘ fun w : {w : SymmInf // LeftWeakLE w π} ↦ paddedSchubert R π w.1) =
      fun w ↦ schubertPoly R w.1 := funext fun w ↦ by
    simp [ev, paddedSchubert_def, evalYOne_padPoly]
  exact LinearIndependent.of_comp ev
    (hcomp ▸ (schubertPoly_linearIndependent (R := R)).comp _ Subtype.val_injective)

/-- `paddedSchubertSpan R π` is invariant under `deltaOp R`. -/
theorem deltaOp_mem_paddedSchubertSpan {R : Type*} [CommRing R] {π : SymmInf}
    (hπ : IsDominant π) {f : MvPolynomial (ℕ ⊕ ℕ) R} (hf : f ∈ paddedSchubertSpan R π) :
    deltaOp R f ∈ paddedSchubertSpan R π := by
  obtain ⟨n, hπn⟩ := exists_mem_symmSubgroup π
  induction hf using Submodule.span_induction with
  | mem _ hg =>
    obtain ⟨w, hwπ, rfl⟩ := hg
    rw [delta_paddedSchubert R hπ hπn hwπ]
    exact Submodule.sum_mem _ fun v hv ↦ Submodule.smul_mem _ _
      (paddedSchubert_mem_paddedSchubertSpan R
        ((leftBruhatCoverUnder_def _ _ _).mp ((mem_leftBruhatCoversUnder_iff hπn).mp hv)).2)
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

/-- `paddedSchubertSpan R π` is invariant under `nablaOp R`. -/
theorem nablaOp_mem_paddedSchubertSpan {R : Type*} [CommRing R] {π : SymmInf}
    (hπ : IsDominant π) {f : MvPolynomial (ℕ ⊕ ℕ) R} (hf : f ∈ paddedSchubertSpan R π) :
    nablaOp R f ∈ paddedSchubertSpan R π := by
  induction hf using Submodule.span_induction with
  | mem _ hg =>
    obtain ⟨w, hwπ, rfl⟩ := hg
    obtain ⟨n, hw⟩ := exists_mem_symmSubgroup w
    rw [nablaOp_paddedSchubert R hw hπ hwπ]
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
      (paddedSchubert_mem_paddedSchubertSpan R ?_)
    have hlt := (Finset.mem_filter.mp hk).2
    have hsw : LeftWeakLE (simpleReflection k * w) w := by
      rw [leftWeakLE_def]
      have hmul : w * (simpleReflection k * w)⁻¹ = simpleReflection k := by
        rw [mul_inv_rev, simpleReflection_inv, ← mul_assoc, mul_inv_cancel, one_mul]
      have hadd : coxeterLength (simpleReflection k * w) + 1 = coxeterLength w := by
        rw [← coxeterLength_inv (simpleReflection k * w), mul_inv_rev, simpleReflection_inv,
          ← coxeterLength_inv w] at hlt ⊢
        exact coxeterLength_mul_simpleReflection_add_one_of_gt
          (coxeterLength_mul_simpleReflection_lt_iff.mp hlt)
      rw [hmul, coxeterLength_simpleReflection]; omega
    exact hsw.trans hwπ
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

/-- `paddedSchubertSpan R π` is invariant under `hOp R`. -/
theorem hOp_mem_paddedSchubertSpan {R : Type*} [CommRing R] {π : SymmInf}
    (hπ : IsDominant π) {f : MvPolynomial (ℕ ⊕ ℕ) R} (hf : f ∈ paddedSchubertSpan R π) :
    hOp R f ∈ paddedSchubertSpan R π := by
  have hlie := LinearMap.congr_fun (lie_deltaOp_nablaOp R) f
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp] at hlie
  rw [← hlie]
  exact Submodule.sub_mem _
    (deltaOp_mem_paddedSchubertSpan hπ (nablaOp_mem_paddedSchubertSpan hπ hf))
    (nablaOp_mem_paddedSchubertSpan hπ (deltaOp_mem_paddedSchubertSpan hπ hf))

section RestrictedSl2

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Restriction of `deltaOp R` to `paddedSchubertSpan R π`. -/
noncomputable def subrepDeltaOp (R : Type*) [CommRing R] {π : SymmInf} (hπ : IsDominant π) :
    Module.End R (paddedSchubertSpan R π) :=
  (deltaOp R).restrict fun _ hf ↦ deltaOp_mem_paddedSchubertSpan hπ hf

/-- Restriction of `nablaOp R` to `paddedSchubertSpan R π`. -/
noncomputable def subrepNablaOp (R : Type*) [CommRing R] {π : SymmInf} (hπ : IsDominant π) :
    Module.End R (paddedSchubertSpan R π) :=
  (nablaOp R).restrict fun _ hf ↦ nablaOp_mem_paddedSchubertSpan hπ hf

/-- Restriction of `hOp R` to `paddedSchubertSpan R π`. -/
noncomputable def subrepHOp (R : Type*) [CommRing R] {π : SymmInf} (hπ : IsDominant π) :
    Module.End R (paddedSchubertSpan R π) :=
  (hOp R).restrict fun _ hf ↦ hOp_mem_paddedSchubertSpan hπ hf

/-- `paddedSchubertSpan R π` is an `sl₂`-subrepresentation when `(2 : R) ≠ 0`, `π` is dominant,
and `π ≠ 1` (`1_introduction.tex:56`). -/
theorem isSl2Triple_paddedSchubertSpan {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0)
    {π : SymmInf} (hπ : IsDominant π) (hπne : π ≠ 1) :
    IsSl2Triple (subrepHOp R hπ) (subrepDeltaOp R hπ) (subrepNablaOp R hπ) := by
  refine ⟨fun hzero ↦ ?_,
    LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext <| by
      simpa [Ring.lie_def, subrepDeltaOp, subrepNablaOp, subrepHOp, mul_apply_eq_comp] using
        LinearMap.congr_fun (lie_deltaOp_nablaOp R) x,
    LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext <| by
      simpa [Ring.lie_def, subrepDeltaOp, subrepHOp, mul_apply_eq_comp, two_smul] using
        LinearMap.congr_fun (lie_hOp_deltaOp R) x,
    LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext <| by
      simpa [Ring.lie_def, subrepNablaOp, subrepHOp, mul_apply_eq_comp, two_smul] using
        LinearMap.congr_fun (lie_hOp_nablaOp R) x⟩
  have h1_eq : (1 : MvPolynomial ℕ R) = MvPolynomial.monomial 0 1 := by
    rw [MvPolynomial.monomial_zero', MvPolynomial.C_1]
  have h1_val : hOp R (paddedSchubert R π 1) =
      -((coxeterLength π : ℕ) : R) • paddedSchubert R π 1 := by
    rw [paddedSchubert_def, schubertPoly_one, h1_eq, padPoly_monomial,
      Finsupp.embDomain_zero, zero_add, tsub_zero, hOp_monomial]
    congr 1
    rw [Finsupp.sum_embDomain]
    simp only [Finsupp.sum, Function.Embedding.coeFn_mk, Finset.sum_neg_distrib, ← Nat.cast_sum]
    rw [← sum_lehmerCode_eq_coxeterLength π, Finsupp.sum]
  have h1_zero : ((coxeterLength π : ℕ) : R) = 0 := by
    have hv := congrArg (fun x : paddedSchubertSpan R π ↦
      x.1.coeff ((lehmerCode π).embDomain ⟨Sum.inr, Sum.inr_injective⟩))
      (LinearMap.congr_fun hzero ⟨paddedSchubert R π 1,
        paddedSchubert_mem_paddedSchubertSpan R (one_leftWeakLE π)⟩)
    simp only [subrepHOp, LinearMap.coe_restrict_apply, LinearMap.zero_apply,
      ZeroMemClass.coe_zero, h1_val] at hv
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
      paddedSchubert_def, schubertPoly_one, h1_eq, padPoly_monomial, Finsupp.embDomain_zero,
      zero_add, tsub_zero, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, ite_eq_left rfl,
      smul_eq_mul, mul_one, neg_eq_zero] at hv
    exact hv
  obtain ⟨k, hk_inv⟩ : ∃ k : ℕ, (k, k + 1) ∈ inversionFinset π := by
    by_contra! hno
    have hmono : Monotone (π : Equiv.Perm ℕ) := monotone_nat_of_le_succ fun i ↦ by
      by_contra! hgt
      exact hno i (mem_inversionFinset_iff.mpr ⟨Nat.lt_succ_self i, hgt⟩)
    have hstrict : StrictMono (π : Equiv.Perm ℕ) :=
      hmono.strictMono_of_injective (π : Equiv.Perm ℕ).injective
    obtain ⟨n, hπn⟩ := exists_mem_symmSubgroup π
    have hsum_eq : ∑ i ∈ Finset.range n, (π : Equiv.Perm ℕ) i = ∑ i ∈ Finset.range n, i := by
      refine Finset.sum_bij (fun i _ ↦ (π : Equiv.Perm ℕ) i) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (apply_lt_of_mem_symmSubgroup hπn (Finset.mem_range.mp hi))
      · intro i _ j _ hij; exact (π : Equiv.Perm ℕ).injective hij
      · intro j hj
        refine ⟨((π⁻¹ : SymmInf) : Equiv.Perm ℕ) j,
          Finset.mem_range.mpr
            (apply_lt_of_mem_symmSubgroup (inv_mem hπn) (Finset.mem_range.mp hj)),
          ?_⟩
        simp
      · intro _ _; rfl
    have hid : ∀ i ∈ Finset.range n, i = (π : Equiv.Perm ℕ) i :=
      (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hstrict.id_le i)).mp hsum_eq.symm
    apply hπne
    ext i
    by_cases hi : i < n
    · exact (hid i (Finset.mem_range.mpr hi)).symm
    · exact hπn i (not_lt.mp hi)
  have hw_le : LeftWeakLE (simpleReflection k) π := by
    rw [leftWeakLE_def, simpleReflection_inv, coxeterLength_simpleReflection]
    exact coxeterLength_mul_simpleReflection_add_one_of_gt (mem_inversionFinset_iff.mp hk_inv).2
  have hk_code : 1 ≤ lehmerCode π k := by
    obtain ⟨n, hπn⟩ := exists_mem_symmSubgroup π
    have hk1_lt : k + 1 < n := by
      by_contra! hkn
      have h1 := hπn (k + 1) hkn
      have hgt := (mem_inversionFinset_iff.mp hk_inv).2
      dsimp only at hgt
      by_cases hkn0 : k < n
      · have := apply_lt_of_mem_symmSubgroup hπn hkn0; omega
      · rw [hπn k (not_lt.mp hkn0)] at hgt; omega
    rw [lehmerCode_apply_eq_card_Ioo hπn k]
    exact Finset.card_pos.mpr ⟨k + 1, Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨Nat.lt_succ_self k, hk1_lt⟩, (mem_inversionFinset_iff.mp hk_inv).2⟩⟩
  have hr_code : ∀ r ∈ Finset.range (k + 1), 1 ≤ lehmerCode π r := fun r hr ↦
    hk_code.trans (hπ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
  have hs_val : hOp R (paddedSchubert R π (simpleReflection k)) =
      (2 : R) • paddedSchubert R π (simpleReflection k) := by
    rw [paddedSchubert_def, schubertPoly_simpleReflection, padPoly_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hX : (MvPolynomial.X r : MvPolynomial ℕ R) =
        MvPolynomial.monomial (Finsupp.single r 1) 1 := by
      simp [MvPolynomial.X]
    rw [hX, padPoly_monomial, hOp_monomial]
    congr 1
    let φ : ℕ ⊕ ℕ → ℕ →+ R := fun x ↦ match x with
      | Sum.inl _ => Nat.castAddMonoidHom R
      | Sum.inr _ => -Nat.castAddMonoidHom R
    trans ((Finsupp.single r 1).embDomain ⟨Sum.inl, Sum.inl_injective⟩ +
      (lehmerCode π - Finsupp.single r 1).embDomain ⟨Sum.inr, Sum.inr_injective⟩).sum
        (fun x c ↦ φ x c)
    · refine Finsupp.sum_congr fun x _ ↦ ?_
      rcases x with _ | _ <;> simp [φ]
    rw [Finsupp.sum_add_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp),
      Finsupp.sum_embDomain, Finsupp.sum_embDomain]
    simp only [Function.Embedding.coeFn_mk]
    have hsum1 : ((Finsupp.single r 1).sum fun x c ↦ φ (Sum.inl x) c) = (1 : R) := by
      simp [φ]
    have hsum2 : ((lehmerCode π - Finsupp.single r 1).sum fun x c ↦ φ (Sum.inr x) c) =
        (1 : R) := by
      have hr_mem : r ∈ (lehmerCode π).support :=
        Finsupp.mem_support_iff.mpr (by have := hr_code r hr; omega)
      have hsub1 : (lehmerCode π - Finsupp.single r 1).support ⊆ (lehmerCode π).support :=
        Finsupp.support_tsub
      have hsum_eq : ∑ i ∈ (lehmerCode π - Finsupp.single r 1).support,
            ((lehmerCode π - Finsupp.single r 1 : ℕ →₀ ℕ) i) =
          ∑ i ∈ (lehmerCode π).support, ((lehmerCode π - Finsupp.single r 1 : ℕ →₀ ℕ) i) :=
        Finset.sum_subset hsub1 fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi
      have hsum_s : ∑ i ∈ (lehmerCode π).support, (Finsupp.single r 1) i = 1 := by
        rw [Finset.sum_eq_single r (fun i _ hi ↦ Finsupp.single_eq_of_ne hi)
          (fun h ↦ absurd hr_mem h), Finsupp.single_eq_same]
      have hsum_add : ∑ i ∈ (lehmerCode π).support,
            ((lehmerCode π - Finsupp.single r 1 : ℕ →₀ ℕ) i) +
          ∑ i ∈ (lehmerCode π).support, (Finsupp.single r 1) i = coxeterLength π := by
        rw [← Finset.sum_add_distrib, ← sum_lehmerCode_eq_coxeterLength π, Finsupp.sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hir : i = r
        · rw [hir]; have := hr_code r hr; simp; omega
        · simp [hir]
      have hsub : ∑ i ∈ (lehmerCode π - Finsupp.single r 1).support,
          ((lehmerCode π - Finsupp.single r 1 : ℕ →₀ ℕ) i) + 1 = coxeterLength π := by omega
      have hcast : ((∑ i ∈ (lehmerCode π - Finsupp.single r 1).support,
          ((lehmerCode π - Finsupp.single r 1 : ℕ →₀ ℕ) i) : ℕ) : R) + 1 = 0 := by
        rw [← Nat.cast_one (R := R), ← Nat.cast_add, hsub, h1_zero]
      simp only [φ, Finsupp.sum, AddMonoidHom.neg_apply, Nat.coe_castAddMonoidHom,
        Finset.sum_neg_distrib, ← Nat.cast_sum]
      exact neg_eq_of_add_eq_zero_right hcast
    rw [hsum1, hsum2, one_add_one_eq_two]
  let exp0 : ℕ ⊕ ℕ →₀ ℕ :=
    (Finsupp.single 0 1).embDomain ⟨Sum.inl, Sum.inl_injective⟩ +
      (lehmerCode π - Finsupp.single 0 1).embDomain ⟨Sum.inr, Sum.inr_injective⟩
  have hzero_k := congrArg (fun x : paddedSchubertSpan R π ↦ x.1.coeff exp0)
    (LinearMap.congr_fun hzero ⟨paddedSchubert R π (simpleReflection k),
      paddedSchubert_mem_paddedSchubertSpan R hw_le⟩)
  simp only [subrepHOp, LinearMap.coe_restrict_apply, LinearMap.zero_apply,
    ZeroMemClass.coe_zero, hs_val, MvPolynomial.coeff_smul, smul_eq_mul] at hzero_k
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hzero_k
  have hcoeff1 : (paddedSchubert R π (simpleReflection k)).coeff exp0 = 1 := by
    rw [paddedSchubert_def, schubertPoly_simpleReflection, padPoly_sum, MvPolynomial.coeff_sum]
    have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
    rw [Finset.sum_eq_single 0]
    · have hX0 : (MvPolynomial.X 0 : MvPolynomial ℕ R) =
          MvPolynomial.monomial (Finsupp.single 0 1) 1 := by simp [MvPolynomial.X]
      rw [hX0, padPoly_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro r _ hr0
      have hXr : (MvPolynomial.X r : MvPolynomial ℕ R) =
          MvPolynomial.monomial (Finsupp.single r 1) 1 := by simp [MvPolynomial.X]
      rw [hXr, padPoly_monomial, MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq
      have hl : ∀ s : ℕ, (((Finsupp.single s 1).embDomain ⟨Sum.inl, Sum.inl_injective⟩ +
          (lehmerCode π - Finsupp.single s 1).embDomain ⟨Sum.inr, Sum.inr_injective⟩) :
          ℕ ⊕ ℕ →₀ ℕ) (Sum.inl 0) = if s = 0 then 1 else 0 := fun s ↦ by
        have h0 : (Sum.inl 0 : ℕ ⊕ ℕ) = (⟨Sum.inl, Sum.inl_injective⟩ : ℕ ↪ ℕ ⊕ ℕ) 0 := rfl
        rw [Finsupp.add_apply, h0, Finsupp.embDomain_apply_self,
          Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨_, h⟩; cases h),
          add_zero, Finsupp.single_apply]
      have hv := congrArg (fun e : ℕ ⊕ ℕ →₀ ℕ ↦ e (Sum.inl 0)) heq
      dsimp only [exp0] at hv
      rw [hl r, hl 0, ite_eq_left rfl, ite_eq_right hr0] at hv
      exact zero_ne_one hv
    · intro hnot; exact absurd h0_mem hnot
  rw [hcoeff1, mul_one] at hzero_k
  exact h2 hzero_k

end RestrictedSl2

end Sl2Subrepresentation

end Papers.arxiv_2508_11879
