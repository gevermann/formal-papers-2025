module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin D. Kim, Daniel Alabi, Lav R.
   Varshney, "Scalable Multiterminal Key Agreement via Error-Correcting Codes", arXiv:2512.18025
   (v1), https://arxiv.org/abs/2512.18025v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18025.ConverseAndCapacity
public import PaperLib.Combinatorics.Matroid.GenericMatrix
public import PaperLib.Combinatorics.Matroid.TuttePolynomial

/-!
# McGill Multivariate Mutual Information of Linear Codes and MDS Maximization

This module formalizes Proposition 2 (`main.tex:393–418`) of `arXiv:2512.18025v1` (*Scalable
Multiterminal Key Agreement via Error-Correcting Codes*):

1. **Subset entropy and Crapo's beta invariant for linear codes**:
   `subsetEntropyReal_linearCodeSourcePMF` establishes
   $H(Z_S) = \mathrm{rk}_{M(G)}(S) \log |F|$ for any linear code `D` with full-row-rank generator
   matrix `G`, and `mcgillMMIPMF_linearCodeSourcePMF_eq_crapoBeta` identifies
   `mcgillMMIPMF (linearCodeSourcePMF D)` with
   $(-1)^{k-1} \beta(M(G)) \log |F|$ for $D \neq \bot$.
2. **Upper bound on Crapo's beta invariant**: `crapoBeta_le_choose` proves
   $\beta(M) \le \binom{|E| - 2}{\mathrm{rk}(M) - 1}$ for every finite matroid with
   $2 \le |E|$ and $1 \le \mathrm{rk}(M)$ via deletion-contraction induction.
3. **MDS column matroids and exact McGill MMI**: `colMatroid_iso_unif_of_isMDS` shows the column
   matroid of any full-row-rank generator matrix of an `(n, k)` MDS code is isomorphic to
   `Matroid.unif k n`, giving `mcgillMMIPMF_linearCodeSourcePMF_of_isMDS` (including the `k = n`
   vanishing case), alongside the direct alternating binomial identity
   `sum_choose_min_eq_alternating_choose` (`main.tex:414–415`).
4. **Magnitude maximization and sign/non-vacuity characterizations**:
   `prop2_mds_max_abs_mcgillMMI` proves that MDS codes maximize
   `|mcgillMMIPMF (linearCodeSourcePMF D)|` among all `(n, k)` linear codes over `F`, paired
   with parity-dependent sign theorems and finite-field non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2512_18025.subsetEntropyReal_linearCodeSourcePMF`: linear-code subset entropy
  via column-matroid rank.
* `Papers.arxiv_2512_18025.mcgillMMIPMF_bot`,
  `Papers.arxiv_2512_18025.mcgillMMIPMF_linearCodeSourcePMF_eq_crapoBeta`: linear-code McGill
  MMI via Crapo's beta invariant.
* `Papers.arxiv_2512_18025.crapoBeta_le_choose`: matroid deletion-contraction upper bound on
  Crapo's beta invariant.
* `Papers.arxiv_2512_18025.colMatroid_iso_unif_of_isMDS`,
  `Papers.arxiv_2512_18025.mcgillMMIPMF_linearCodeSourcePMF_of_isMDS`,
  `Papers.arxiv_2512_18025.sum_choose_min_eq_alternating_choose`,
  `Papers.arxiv_2512_18025.mcgillMMIPMF_linearCodeSourcePMF_eq_zero_of_finrank_eq_card`: MDS
  uniform-matroid identification and exact McGill MMI formula.
* `Papers.arxiv_2512_18025.prop2_mds_max_abs_mcgillMMI`: Proposition 2 magnitude maximization,
  plus sign/positivity theorems and `exists_mds_strict_abs_mcgillMMI_and_signs`.

## Source correspondence

* `main.tex` (`arXiv:2512.18025v1`):
  - Proposition 2 (`main.tex:393–418`): `subsetEntropyReal_linearCodeSourcePMF`,
    `mcgillMMIPMF_linearCodeSourcePMF_eq_crapoBeta`, `crapoBeta_le_choose`,
    `colMatroid_iso_unif_of_isMDS`, `mcgillMMIPMF_linearCodeSourcePMF_of_isMDS`,
    `sum_choose_min_eq_alternating_choose`,
    `mcgillMMIPMF_linearCodeSourcePMF_eq_zero_of_finrank_eq_card`,
    `prop2_mds_max_abs_mcgillMMI`, sign and non-vacuity theorems.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix
open MeasureTheory InformationTheory

namespace Papers.arxiv_2512_18025

/-! ### 1. Linear-Code Subset Entropy and Crapo Beta Formula -/

section LinearCodeMcGillMMI

private lemma measurable_of_finite_code {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (f : X → Y) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private lemma uniformFintype_map_equiv {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (e : X ≃ Y) :
    (PMF.uniformFintype X).map e = PMF.uniformFintype Y := by
  classical
  ext y
  rw [PMF.map_apply, PMF.uniformFintype_apply, tsum_eq_single (e.symm y)]
  · simp [Fintype.card_congr e]
  · intro x hx
    have hne : y ≠ e x := fun h ↦ hx (e.symm_apply_eq.mpr h).symm
    simp [hne]

private lemma pmfShannonEntropyReal_uniformFintype_map_linearMap {F U W : Type*} [Field F]
    [Fintype F] [AddCommGroup U] [Module F U] [Fintype U] [AddCommGroup W] [Module F W]
    [Fintype W] (φ : U →ₗ[F] W) :
    pmfShannonEntropyReal ((PMF.uniformFintype U).map φ) =
      (Module.finrank F (LinearMap.range φ) : ℝ) * Real.log (Fintype.card F) := by
  classical
  let R := LinearMap.range φ
  let K := LinearMap.ker φ
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Fintype K := Fintype.ofFinite K
  have _ : Nonempty R := ⟨0⟩
  have hcomp : (⇑φ : U → W) = Subtype.val ∘ ⇑φ.rangeRestrict := rfl
  rw [hcomp, ← PMF.map_comp, pmfShannonEntropyReal_map_of_injective _ Subtype.coe_injective]
  have hsurj : Function.Surjective φ.rangeRestrict := LinearMap.surjective_rangeRestrict φ
  have hcard_eq : Fintype.card U = Fintype.card K * Fintype.card R := by
    have hdim := LinearMap.finrank_range_add_finrank_ker φ
    rw [Module.card_eq_pow_finrank (K := F) (V := U),
      Module.card_eq_pow_finrank (K := F) (V := K),
      Module.card_eq_pow_finrank (K := F) (V := R), ← pow_add, add_comm, hdim]
  have hunif : (PMF.uniformFintype U).map φ.rangeRestrict = PMF.uniformFintype R := by
    ext y
    obtain ⟨u₀, hu₀⟩ := hsurj y
    rw [PMF.map_apply, PMF.uniformFintype_apply, tsum_fintype]
    have heq_fib : (Finset.univ.filter fun u : U ↦ y = φ.rangeRestrict u).card =
        Fintype.card K := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun u := ⟨u.1 - u₀, by
            have hmem := (Finset.mem_filter.mp u.2).2
            rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
            have h1 : φ.rangeRestrict u.1 = φ.rangeRestrict u₀ := hmem.symm.trans hu₀.symm
            exact Subtype.ext_iff.mp h1⟩
          invFun z := ⟨u₀ + z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hz : φ z.1 = 0 := z.2
            have hadd : φ.rangeRestrict (u₀ + z.1) = y := by
              apply Subtype.ext
              change φ (u₀ + z.1) = y.1
              rw [map_add, hz, add_zero]
              exact congrArg Subtype.val hu₀
            exact hadd.symm⟩⟩
          left_inv u := Subtype.ext (add_sub_cancel u₀ u.1)
          right_inv z := Subtype.ext (add_sub_cancel_left u₀ z.1) }
    trans ((Finset.univ.filter fun u : U ↦ y = φ.rangeRestrict u).card : ℝ≥0∞) *
        (Fintype.card U : ℝ≥0∞)⁻¹
    · rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs <;> simp [PMF.uniformFintype_apply]
    · rw [heq_fib, hcard_eq, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)), ← mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), one_mul]
  rw [hunif, (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype R)).mpr rfl,
    Module.card_eq_pow_finrank (K := F) (V := R), Nat.cast_pow, Real.log_pow]

/-- Real-valued subset Shannon entropy $H(Z_S)$ of a uniform linear-code source equals
$\mathrm{rk}_{M(G)}(S) \log |F|$ for any full-row-rank generator matrix `G` of `D`
(`main.tex:396–410`). -/
theorem subsetEntropyReal_linearCodeSourcePMF {F V κ : Type*} [Field F] [Fintype F] [Fintype V]
    [Fintype κ] {D : TauCeti.LinearCode F V} {G : Matrix κ V F}
    (hG : D.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) (S : Finset V) :
    let _ : MeasurableSpace F := ⊤
    subsetEntropyReal (linearCodeSourcePMF D).toMeasure S =
      (G.colMatroid.rk (S : Set V) : ℝ) * Real.log (Fintype.card F) := by
  intro _
  classical
  let _ : DecidableEq V := Classical.decEq V
  have _ : MeasurableSingletonClass F := ⟨fun _ ↦ trivial⟩
  let _ : Fintype D := Fintype.ofFinite D
  have _ : Nonempty D := ⟨0⟩
  have hmeas_res : Measurable (S.restrict : (V → F) → (S → F)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hmeas_val : Measurable (Subtype.val : D → (V → F)) := measurable_of_finite_code _
  rw [subsetEntropyReal_eq_shannonEntropyReal, linearCodeSourcePMF_eq D,
    ← PMF.toMeasure_map Subtype.val (PMF.uniformFintype D) hmeas_val,
    Measure.map_map hmeas_res hmeas_val,
    PMF.toMeasure_map (S.restrict ∘ Subtype.val) (PMF.uniformFintype D)
      (hmeas_res.comp hmeas_val), shannonEntropyReal_toMeasure]
  let enc := hG.encodingEquiv hli
  let M : Matrix κ S F := G.submatrix id Subtype.val
  let φ : (κ → F) →ₗ[F] (S → F) := M.vecMulLinear
  have hcomp : (S.restrict ∘ Subtype.val) ∘ enc.toEquiv = ⇑φ := by
    ext a i
    change (enc a : V → F) i.1 = (a ᵥ* M) i
    rw [hG.coe_encodingEquiv_apply hli a, Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum]
    simp [M]
  rw [← uniformFintype_map_equiv enc.toEquiv, PMF.map_comp, hcomp,
    pmfShannonEntropyReal_uniformFintype_map_linearMap φ]
  congr 1
  have hspan_eq : (fun j i ↦ G i j) '' (S : Set V) = Set.range Mᵀ.row := by
    ext v
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, Subtype.exists]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, rfl⟩
  rw [G.colMatroid_rk_eq_finrank (S : Set V), hspan_eq, ← Matrix.rank_eq_finrank_span_row,
    Matrix.rank_transpose, ← Matrix.finrank_generatedBy, Matrix.generatedBy_def]

/-- McGill's MMI of the zero code `⊥ : TauCeti.LinearCode F V` vanishes. -/
theorem mcgillMMIPMF_bot {F V : Type*} [Field F] [Fintype F] [Fintype V] :
    mcgillMMIPMF (linearCodeSourcePMF (⊥ : TauCeti.LinearCode F V)) = 0 := by
  classical
  have hpmf : linearCodeSourcePMF (⊥ : TauCeti.LinearCode F V) = PMF.pure 0 := by
    ext x
    rw [linearCodeSourcePMF_apply]
    by_cases hx : x = 0
    · subst hx
      simp
    · have hnot : x ∉ (⊥ : TauCeti.LinearCode F V) := fun h ↦ hx ((Submodule.mem_bot F).mp h)
      simp [hnot, PMF.pure_apply, hx]
  let _ : MeasurableSpace F := ⊤
  have _ : MeasurableSingletonClass F := ⟨fun _ ↦ trivial⟩
  have hzero : ∀ S : Finset V, subsetEntropyReal (PMF.pure (0 : V → F)).toMeasure S = 0 := by
    intro S
    rw [subsetEntropyReal_eq_shannonEntropyReal, PMF.toMeasure_pure, Measure.map_dirac 0,
      shannonEntropyReal_dirac]
  rw [mcgillMMIPMF_def]
  dsimp only
  rw [hpmf, mcgillMMI_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Finset.sum_eq_zero (fun S _ ↦ hzero S), mul_zero]

private lemma colMatroid_rank_eq_finrank {F V κ : Type*} [Field F] [Finite V] [Fintype κ]
    {D : TauCeti.LinearCode F V} {G : Matrix κ V F} (hG : D.IsGeneratorMatrix G) :
    G.colMatroid.rank = Module.finrank F D := by
  cases nonempty_fintype V
  have hspan : (fun j i ↦ G i j) '' (Set.univ : Set V) = Set.range Gᵀ.row := by
    ext v
    simp only [Set.image_univ, Set.mem_range]
    rfl
  rw [← Matroid.rk_ground, G.colMatroid_ground, G.colMatroid_rk_eq_finrank Set.univ, hspan,
    ← Matrix.rank_eq_finrank_span_row, Matrix.rank_transpose, ← Matrix.finrank_generatedBy,
    (TauCeti.LinearCode.isGeneratorMatrix_def D G).mp hG]

/-- Exact identification of McGill's MMI of a nonzero linear code `D` with Crapo's beta invariant
of its generator-matrix column matroid:
`mcgillMMIPMF (linearCodeSourcePMF D) = (-1)^(k - 1) * β(M(G)) * log |F|`. -/
theorem mcgillMMIPMF_linearCodeSourcePMF_eq_crapoBeta {F V κ : Type*} [Field F] [Fintype F]
    [Fintype V] [Fintype κ] {D : TauCeti.LinearCode F V} (hD : D ≠ ⊥) {G : Matrix κ V F}
    (hG : D.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    mcgillMMIPMF (linearCodeSourcePMF D) =
      (-1 : ℝ) ^ (Module.finrank F D - 1) * (G.colMatroid.crapoBeta : ℝ) *
        Real.log (Fintype.card F) := by
  classical
  have _ : Nontrivial D := Submodule.nontrivial_iff_ne_bot.mpr hD
  have hk_pos : 1 ≤ Module.finrank F D := Module.finrank_pos
  have hrk : G.colMatroid.rank = Module.finrank F D := colMatroid_rank_eq_finrank hG
  rw [mcgillMMIPMF_def]
  dsimp only
  rw [mcgillMMI_eq_sum_nonempty]
  simp_rw [subsetEntropyReal_linearCodeSourcePMF hG hli, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  let _ : Fintype {A : Set V // A ⊆ G.colMatroid.E} := Fintype.ofFinite _
  let e : Finset V ≃ {A : Set V // A ⊆ G.colMatroid.E} :=
    { toFun S := ⟨(S : Set V), G.colMatroid_ground.symm ▸ Set.subset_univ _⟩
      invFun A := A.1.toFinset
      left_inv S := by ext x; simp
      right_inv A := Subtype.ext (Set.coe_toFinset A.1) }
  have hcrapo :
      (G.colMatroid.crapoBeta : ℝ) =
        (-1 : ℝ) ^ Module.finrank F D *
          ∑ S ∈ (Finset.univ : Finset (Finset V)).filter Finset.Nonempty,
            (-1 : ℝ) ^ S.card * (G.colMatroid.rk (S : Set V) : ℝ) := by
    rw [Matroid.crapoBeta_def, hrk, finsum_eq_sum_of_fintype, ← e.sum_comp]
    have hsplit : (Finset.univ : Finset (Finset V)) =
        insert ∅ ((Finset.univ : Finset (Finset V)).filter Finset.Nonempty) := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      exact S.eq_empty_or_nonempty
    have hnot : (∅ : Finset V) ∉ (Finset.univ : Finset (Finset V)).filter Finset.Nonempty := by
      simp
    have hempty : (-1 : ℤ) ^ ((e ∅).1 : Set V).ncard * (G.colMatroid.rk (e ∅).1 : ℤ) = 0 := by
      change (-1 : ℤ) ^ ((∅ : Finset V) : Set V).ncard *
        (G.colMatroid.rk ((∅ : Finset V) : Set V) : ℤ) = 0
      rw [Finset.coe_empty, Matroid.rk_empty]
      norm_num
    conv_lhs => rw [hsplit]
    rw [Finset.sum_insert hnot, hempty, zero_add]
    push_cast
    refine congrArg _ (Finset.sum_congr rfl fun S _ ↦ ?_)
    change (-1 : ℝ) ^ (S : Set V).ncard * (G.colMatroid.rk (S : Set V) : ℝ) = _
    rw [Set.ncard_coe_finset]
  rw [hcrapo, ← mul_assoc, ← pow_add,
    show (Module.finrank F D - 1) + Module.finrank F D = 2 * (Module.finrank F D - 1) + 1 by
      omega,
    pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.mem_filter.mp hS).2
  have hpow : (-1 : ℝ) ^ S.card = -((-1 : ℝ) ^ (S.card - 1)) := by
    conv_lhs => rw [show S.card = (S.card - 1) + 1 by omega, pow_succ]
    ring
  rw [hpow]
  ring

end LinearCodeMcGillMMI

/-! ### 2. Matroid Deletion-Contraction Bound on Crapo's Beta Invariant -/

section CrapoBetaBound

private lemma isLoop_of_rank_eq_zero {α : Type*} {M : Matroid α} [Matroid.RankFinite M]
    (hrk : M.rank = 0) {e : α} (he : e ∈ M.E) : M.IsLoop e := by
  by_contra hnl
  have hind : M.Indep {e} := (Matroid.isNonloop_of_not_isLoop he hnl).indep
  have hle : M.rk {e} ≤ M.rank := M.rk_le_rank {e}
  rw [hind.rk_eq_ncard, Set.ncard_singleton, hrk] at hle
  omega

private lemma isColoop_of_ground_eq_singleton_rank_one {α : Type*} {M : Matroid α}
    {f : α} (hE : M.E = {f}) (hrk : M.rank = 1) : M.IsColoop f := by
  refine Matroid.isColoop_iff_forall_mem_isBase.mpr fun B hB ↦ ?_
  have hBne : B.Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hB.ncard_eq_rank, hrk]; omega)
  obtain ⟨x, hxB⟩ := hBne
  have hxf : x = f := by simpa [hE] using hB.subset_ground hxB
  exact hxf ▸ hxB

/-- Deletion-contraction upper bound on Crapo's beta invariant (`main.tex:393–418`):
for any finite matroid `M` with `2 ≤ M.E.ncard` and `1 ≤ M.rank`,
$\beta(M) \le \binom{|E(M)| - 2}{\mathrm{rk}(M) - 1}$. -/
theorem crapoBeta_le_choose {α : Type*} (M : Matroid α) [M.Finite]
    (hcard : 2 ≤ M.E.ncard) (hrank : 1 ≤ M.rank) :
    M.crapoBeta ≤ (Nat.choose (M.E.ncard - 2) (M.rank - 1) : ℤ) := by
  suffices h : ∀ (n : ℕ) (M : Matroid α) [M.Finite],
      M.E.ncard = n → 2 ≤ M.E.ncard → 1 ≤ M.rank →
        M.crapoBeta ≤ (Nat.choose (M.E.ncard - 2) (M.rank - 1) : ℤ) from
    h M.E.ncard M rfl hcard hrank
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M _ hn hcard hrank
    by_cases hloop : ∃ e, M.IsLoop e
    · obtain ⟨e, he⟩ := hloop
      rw [he.crapoBeta_eq_zero]
      exact Int.natCast_nonneg _
    · by_cases hcoloop : ∃ e, M.IsColoop e
      · obtain ⟨e, he⟩ := hcoloop
        rw [he.crapoBeta_eq_zero_of_two_le_ncard hcard]
        exact Int.natCast_nonneg _
      · push Not at hloop hcoloop
        obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (by omega : M.E.ncard ≠ 0)
        have hl : ¬ M.IsLoop e := hloop e
        have hc : ¬ M.IsColoop e := hcoloop e
        have hnl : M.IsNonloop e := Matroid.isNonloop_of_not_isLoop he hl
        have hnc : (M.E \ {e}).ncard + 1 = M.E.ncard :=
          Set.ncard_sdiff_singleton_add_one he M.ground_finite
        have hdel_rk : (M.delete {e}).rank = M.rank := Matroid.deleteElem_rank_eq_of_not_isColoop hc
        have hcon_rk : (M.contract {e}).rank + 1 = M.rank := hnl.contractElem_rank_add_one_eq
        rw [Matroid.crapoBeta_eq_add_of_not_isLoop_of_not_isColoop he hl hc]
        by_cases h2 : M.E.ncard = 2
        · have hdel_ncard : (M.delete {e}).E.ncard = 1 := by rw [Matroid.delete_ground]; omega
          have hdel_e : (M.E \ {e}).ncard = 1 := by rwa [← Matroid.delete_ground]
          obtain ⟨f, hf⟩ := Set.ncard_eq_one.mp hdel_e
          have hdel_le : (M.delete {e}).rank ≤ 1 := by
            rw [← Matroid.rk_ground]
            exact ((M.delete {e}).rk_le_ncard (M.delete {e}).ground_finite).trans_eq hdel_ncard
          have hrk1 : M.rank = 1 := by omega
          have hdel_col : (M.delete {e}).IsColoop f :=
            isColoop_of_ground_eq_singleton_rank_one (by rw [Matroid.delete_ground, hf])
              (by rw [hdel_rk, hrk1])
          have hcon_loop : (M.contract {e}).IsLoop f :=
            isLoop_of_rank_eq_zero (by omega)
              (by rw [Matroid.contract_ground, hf]; exact Set.mem_singleton f)
          rw [Matroid.crapoBeta_eq_one_of_ground_eq_singleton
              (by rw [Matroid.delete_ground, hf]) hdel_col,
            hcon_loop.crapoBeta_eq_zero, add_zero, h2, hrk1]
          simp
        · have h3 : 3 ≤ M.E.ncard := by omega
          have hdel_card : 2 ≤ (M.delete {e}).E.ncard := by rw [Matroid.delete_ground]; omega
          have hcon_card : 2 ≤ (M.contract {e}).E.ncard := by rw [Matroid.contract_ground]; omega
          have hdel_lt : (M.delete {e}).E.ncard < n := by rw [Matroid.delete_ground, ← hn]; omega
          have hcon_lt : (M.contract {e}).E.ncard < n := by
            rw [Matroid.contract_ground, ← hn]; omega
          have ih_del := ih (M.delete {e}).E.ncard hdel_lt (M.delete {e}) rfl hdel_card (by omega)
          rw [hdel_rk, Matroid.delete_ground] at ih_del
          by_cases hr1 : M.rank = 1
          · obtain ⟨f, hf⟩ :=
              Set.nonempty_of_ncard_ne_zero (by omega : (M.contract {e}).E.ncard ≠ 0)
            have hcon_loop : (M.contract {e}).IsLoop f := isLoop_of_rank_eq_zero (by omega) hf
            rw [hcon_loop.crapoBeta_eq_zero, add_zero, hr1]
            simpa [Nat.choose_zero_right] using ih_del.trans (by simp [hr1])
          · have hr2 : 2 ≤ M.rank := by omega
            have ih_con :=
              ih (M.contract {e}).E.ncard hcon_lt (M.contract {e}) rfl hcon_card (by omega)
            rw [Matroid.contract_ground] at ih_con
            have hchoose : Nat.choose (M.E.ncard - 2) (M.rank - 1) =
                Nat.choose ((M.E \ {e}).ncard - 2) ((M.contract {e}).rank - 1) +
                  Nat.choose ((M.E \ {e}).ncard - 2) (M.rank - 1) := by
              rw [show M.E.ncard - 2 = (M.E.ncard - 3) + 1 by omega,
                show (M.E \ {e}).ncard - 2 = M.E.ncard - 3 by omega,
                show M.rank - 1 = (M.rank - 2) + 1 by omega,
                show (M.contract {e}).rank - 1 = M.rank - 2 by omega]
              exact Nat.choose_succ_succ (M.E.ncard - 3) (M.rank - 2)
            rw [hchoose, Nat.cast_add]
            linarith only [ih_del, ih_con]

end CrapoBetaBound

/-! ### 3. MDS Column Matroid Isomorphism and Exact McGill MMI -/

section MDSMcGillMMI

/-- The column matroid of any full-row-rank generator matrix `G : Matrix (Fin k) V F` of an
`(n, k)` MDS linear code `C` is isomorphic to the uniform matroid `Matroid.unif k n`
(`main.tex:396–416`). -/
theorem colMatroid_iso_unif_of_isMDS {F V : Type*} [Field F] [DecidableEq F] [Fintype V]
    {C : TauCeti.LinearCode F V} (hMDS : TauCeti.IsMDS C) (e : V ≃ Fin (Fintype.card V))
    {k : ℕ} {G : Matrix (Fin k) V F} (hG : C.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) :
    G.colMatroid.IsIso (Matroid.unif k (Fintype.card V)) := by
  classical
  have hk_eq : k = Module.finrank F C := by
    simpa [Fintype.card_fin] using
      TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
  have hk_le : k ≤ Fintype.card V := by
    rw [hk_eq]
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hcol_indep : ∀ s : Set V, s.ncard = k → LinearIndepOn F G.col s := by
    intro s hs
    exact (TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hMDS.ne_bot hG hli
      |>.mp hMDS) s (hs.trans hk_eq)
  let f : G.colMatroid.E ≃ (Matroid.unif k (Fintype.card V)).E :=
    e.subtypeEquiv fun x ↦ by simp
  refine ⟨Matroid.Iso.ofForallIndep f fun I ↦ ?_⟩
  have hcard_img : (((↑) '' (f '' I) : Set (Fin (Fintype.card V)))).encard =
      (((↑) '' I : Set V)).encard := by
    rw [Subtype.val_injective.encard_image, f.injective.encard_image,
      Subtype.val_injective.encard_image]
  rw [Matroid.unif_indep_iff, hcard_img, G.colMatroid_indep_iff]
  let J : Set V := (↑) '' I
  have hJfin : J.Finite := Set.toFinite J
  rw [← hJfin.cast_ncard_eq, Nat.cast_le]
  constructor
  · intro hJli
    have hcard_le : Fintype.card J ≤ Module.finrank F (Fin k → F) :=
      hJli.fintype_card_le_finrank
    rwa [Module.finrank_fin_fun, Set.fintypeCard_eq_ncard] at hcard_le
  · intro hJle
    have hJf_le : hJfin.toFinset.card ≤ k := by rwa [← Set.ncard_eq_toFinset_card J hJfin]
    obtain ⟨B, hJB, hBcard⟩ := Finset.exists_superset_card_eq hJf_le hk_le
    have hBli : LinearIndepOn F G.col (B : Set V) :=
      hcol_indep (B : Set V) (by rwa [Set.ncard_coe_finset])
    have hsub : J ⊆ (B : Set V) := fun x hx ↦ Finset.mem_coe.mpr (hJB (hJfin.mem_toFinset.mpr hx))
    exact hBli.mono hsub

/-- Exact McGill MMI formula for any `(n, k)` MDS linear code (`main.tex:414–417`): when
`2 ≤ Fintype.card V` and `hMDS : TauCeti.IsMDS C`,
`mcgillMMIPMF (linearCodeSourcePMF C) = (-1)^(k - 1) * (n - 2).choose (k - 1) * log |F|`. -/
theorem mcgillMMIPMF_linearCodeSourcePMF_of_isMDS {F V : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype V] (hV : 2 ≤ Fintype.card V) {C : TauCeti.LinearCode F V}
    (hMDS : TauCeti.IsMDS C) :
    mcgillMMIPMF (linearCodeSourcePMF C) =
      (-1 : ℝ) ^ (Module.finrank F C - 1) *
        (Nat.choose (Fintype.card V - 2) (Module.finrank F C - 1) : ℝ) *
        Real.log (Fintype.card F) := by
  let n := Fintype.card V
  let k := Module.finrank F C
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hMDS.ne_bot
  have hk_pos : 1 ≤ k := Module.finrank_pos
  have hk_le : k ≤ n := by
    simpa only [k, n, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  obtain ⟨G, hG, hli⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
  obtain ⟨iso⟩ := colMatroid_iso_unif_of_isMDS hMDS (Fintype.equivFin V) hG hli
  rw [mcgillMMIPMF_linearCodeSourcePMF_eq_crapoBeta hMDS.ne_bot hG hli, iso.crapoBeta_eq]
  rcases eq_or_lt_of_le hk_le with hkn | hkn
  · have hcoloop : (Matroid.unif k n).IsColoop ⟨0, by omega⟩ := by
      refine Matroid.isColoop_iff_forall_mem_isBase.mpr fun B hB ↦ ?_
      have hBcard : B.encard = n := by
        rw [(Matroid.unif_isBase_iff hk_le).mp hB, hkn]
      have hBnc : B.ncard = n := by
        rw [Set.ncard_def, hBcard, ENat.toNat_natCast]
      have hBuniv : B = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ B)
        (by simp [hBnc]) Set.finite_univ
      exact hBuniv ▸ Set.mem_univ _
    have hEcard : 2 ≤ (Matroid.unif k n).E.ncard := by simpa [Matroid.unif_ground] using hV
    rw [hcoloop.crapoBeta_eq_zero_of_two_le_ncard hEcard,
      Nat.choose_eq_zero_of_lt (by omega : n - 2 < k - 1), Int.cast_zero, Nat.cast_zero]
  · rw [Matroid.unif_crapoBeta hk_pos hkn]
    norm_cast

private lemma alt_sum_choose_range (m t : ℕ) (ht : 1 ≤ t) :
    (∑ r ∈ Finset.range t, (-1 : ℝ) ^ r * (Nat.choose (m + 1) r : ℝ)) =
      (-1 : ℝ) ^ (t - 1) * (Nat.choose m (t - 1) : ℝ) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
    · simp
    · rw [Finset.sum_range_succ, ih ht_pos]
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht_pos
      rw [show s + 1 - 1 = s by omega, Nat.add_sub_cancel, Nat.choose_succ_succ m s,
        Nat.cast_add, mul_add, pow_succ]
      ring

/-- Direct alternating binomial identity for Proposition 2 (`main.tex:414–415`): for `2 ≤ n`
and `1 ≤ k ≤ n`,
$\sum_{i=1}^n (-1)^{i-1} \binom{n}{i} \min(i, k) = (-1)^{k-1} \binom{n-2}{k-1}$. -/
theorem sum_choose_min_eq_alternating_choose {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (∑ i ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (i - 1) * (Nat.choose n i : ℝ) * (min i k : ℝ)) =
      (-1 : ℝ) ^ (k - 1) * (Nat.choose (n - 2) (k - 1) : ℝ) := by
  have hmin : ∀ i : ℕ, (min i k : ℝ) = ∑ j ∈ Finset.Icc 1 k, if j ≤ i then (1 : ℝ) else 0 := by
    intro i
    rw [Finset.sum_boole, ← Nat.cast_min, Nat.cast_inj]
    have hfilt : (Finset.Icc 1 k).filter (· ≤ i) = Finset.Icc 1 (min i k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    omega
  simp_rw [hmin, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.Icc 1 k,
      (∑ i ∈ Finset.Icc 1 n, if j ≤ i then (-1 : ℝ) ^ (i - 1) * (Nat.choose n i : ℝ) else 0) =
        (-1 : ℝ) ^ (j - 1) * (Nat.choose (n - 1) (j - 1) : ℝ) := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    have hsplit : (∑ i ∈ Finset.Icc 1 n,
        if j ≤ i then (-1 : ℝ) ^ (i - 1) * (Nat.choose n i : ℝ) else 0) =
        -((∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i * (Nat.choose n i : ℝ)) -
          ∑ i ∈ Finset.range j, (-1 : ℝ) ^ i * (Nat.choose n i : ℝ)) := by
      have hsub : Finset.range j ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
      rw [← Finset.sum_sdiff_eq_sub hsub, ← Finset.sum_neg_distrib]
      refine Finset.sum_bij_ne_zero (fun i _ _ ↦ i) ?_ (fun _ _ _ _ _ _ h ↦ h) ?_ ?_
      · intro i hi hne
        simp only [Finset.mem_Icc] at hi
        have hji : j ≤ i := by
          by_contra hlt
          simp [hlt] at hne
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.not.mpr (by omega)⟩
      · intro i hi hne
        obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.mp hi
        rw [Finset.mem_range] at hi1 hi2
        refine ⟨i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, rfl⟩
        intro hz
        apply hne
        have hji : j ≤ i := not_lt.mp hi2
        rw [ite_eq_left hji] at hz
        rcases mul_eq_zero.mp hz with hneg | hch
        · exact absurd hneg (pow_ne_zero _ (by norm_num))
        · simp [hch]
      · intro i hi hne
        have hji : j ≤ i := by
          by_contra hlt
          simp [hlt] at hne
        have hpow : (-1 : ℝ) ^ i = (-1 : ℝ) ^ (i - 1) * (-1) := by
          conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
        rw [ite_eq_left hji, hpow]
        ring
    rw [hsplit]
    have hbin : (∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i * (Nat.choose n i : ℝ)) = 0 := by
      have h := add_pow (-1 : ℝ) (1 : ℝ) n
      simp [zero_pow (by omega : n ≠ 0)] at h
      exact h.symm
    have halt := alt_sum_choose_range (n - 1) j hj1
    rw [show n - 1 + 1 = n by omega] at halt
    rw [hbin, halt]
    ring
  rw [Finset.sum_congr rfl hinner]
  have hshift : (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) * (Nat.choose (n - 1) (j - 1) : ℝ)) =
      ∑ r ∈ Finset.range k, (-1 : ℝ) ^ r * (Nat.choose ((n - 2) + 1) r : ℝ) := by
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_range.mpr (by obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj; omega)
    · intro j₁ hj₁ j₂ hj₂ heq
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj₁
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj₂
      omega
    · intro r hr
      exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hr⟩, Nat.add_sub_cancel r 1⟩
    · intro j _
      rw [show n - 2 + 1 = n - 1 by omega]
  rw [hshift, alt_sum_choose_range (n - 2) k hk1]

/-- Subset-entropy summation form of McGill's MMI for an `(n, k)` MDS linear code
(`main.tex:413–414`), bridging `subsetEntropyReal_linearCodeSourcePMF_of_isMDS` directly to the
binomial sum. -/
theorem mcgillMMIPMF_linearCodeSourcePMF_eq_sum_choose_of_isMDS {F V : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Fintype V] {C : TauCeti.LinearCode F V}
    (hMDS : TauCeti.IsMDS C) :
    mcgillMMIPMF (linearCodeSourcePMF C) =
      (∑ i ∈ Finset.Icc 1 (Fintype.card V),
        (-1 : ℝ) ^ (i - 1) * (Nat.choose (Fintype.card V) i : ℝ) *
          (min i (Module.finrank F C) : ℝ)) * Real.log (Fintype.card F) := by
  let _ : MeasurableSpace F := ⊤
  rw [mcgillMMIPMF_def]
  dsimp only
  rw [mcgillMMI_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hS : ∀ S ∈ (Finset.univ : Finset V).powersetCard i,
      subsetEntropyReal (linearCodeSourcePMF C).toMeasure S =
        (min i (Module.finrank F C) : ℝ) * Real.log (Fintype.card F) := by
    intro S hS
    simpa only [(Finset.mem_powersetCard.mp hS).2] using
      subsetEntropyReal_linearCodeSourcePMF_of_isMDS hMDS S
  rw [Finset.sum_congr rfl hS, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    nsmul_eq_mul]
  ring

/-- When an `(n, k)` linear code with `2 ≤ n` has full dimension `k = n`, McGill's MMI vanishes
(`main.tex:417`). -/
theorem mcgillMMIPMF_linearCodeSourcePMF_eq_zero_of_finrank_eq_card {F V : Type*} [Field F]
    [Fintype F] [Fintype V] (hV : 2 ≤ Fintype.card V) {C : TauCeti.LinearCode F V}
    (hk : Module.finrank F C = Fintype.card V) :
    mcgillMMIPMF (linearCodeSourcePMF C) = 0 := by
  classical
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have htop : C = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hk.trans (Module.finrank_fintype_fun_eq_card F).symm)
  have hMDS : TauCeti.IsMDS C := htop ▸ TauCeti.isMDS_top
  rw [mcgillMMIPMF_linearCodeSourcePMF_of_isMDS hV hMDS, hk,
    Nat.choose_eq_zero_of_lt (by omega : Fintype.card V - 2 < Fintype.card V - 1),
    Nat.cast_zero, mul_zero, zero_mul]

end MDSMcGillMMI

/-! ### 4. Proposition 2: MDS Maximization, Sign Characterization, and Non-Vacuity -/

section Prop2Maximization

/-- **MDS codes maximize the magnitude of McGill's MMI** (`main.tex:393–418`): for `2 ≤ |V|`,
any `(n, k)` MDS linear code `C`, and any linear code `D` over `F` with the same dimension
`Module.finrank F D = Module.finrank F C`,
`|mcgillMMIPMF (linearCodeSourcePMF D)| ≤ |mcgillMMIPMF (linearCodeSourcePMF C)|`. -/
theorem prop2_mds_max_abs_mcgillMMI {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype V] (hV : 2 ≤ Fintype.card V) {C D : TauCeti.LinearCode F V}
    (hMDS : TauCeti.IsMDS C) (hdim : Module.finrank F D = Module.finrank F C) :
    |mcgillMMIPMF (linearCodeSourcePMF D)| ≤ |mcgillMMIPMF (linearCodeSourcePMF C)| := by
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hMDS.ne_bot
  have hk_pos : 1 ≤ Module.finrank F C := Module.finrank_pos
  have hD_ne : D ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  obtain ⟨G, hG, hli⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix D
  have hlog_nn : 0 ≤ Real.log (Fintype.card F) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have hD_eq : |mcgillMMIPMF (linearCodeSourcePMF D)| =
      (G.colMatroid.crapoBeta : ℝ) * Real.log (Fintype.card F) := by
    rw [mcgillMMIPMF_linearCodeSourcePMF_eq_crapoBeta hD_ne hG hli, abs_mul, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Int.cast_nonneg G.colMatroid.crapoBeta_nonneg), abs_of_nonneg hlog_nn]
  have hC_eq : |mcgillMMIPMF (linearCodeSourcePMF C)| =
      (Nat.choose (Fintype.card V - 2) (Module.finrank F C - 1) : ℝ) *
        Real.log (Fintype.card F) := by
    rw [mcgillMMIPMF_linearCodeSourcePMF_of_isMDS hV hMDS, abs_mul, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hlog_nn]
  have hrk : G.colMatroid.rank = Module.finrank F D := colMatroid_rank_eq_finrank hG
  have hEcard : G.colMatroid.E.ncard = Fintype.card V := by
    rw [G.colMatroid_ground, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hbeta := crapoBeta_le_choose G.colMatroid (by omega) (by omega)
  have hch : Nat.choose (G.colMatroid.E.ncard - 2) (G.colMatroid.rank - 1) =
      Nat.choose (Fintype.card V - 2) (Module.finrank F C - 1) := by
    rw [hEcard, hrk, hdim]
  rw [hch] at hbeta
  rw [hD_eq, hC_eq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbeta) hlog_nn

/-- For an MDS code of odd dimension `k`, McGill's MMI is nonnegative (`main.tex:417`). -/
theorem mcgillMMIPMF_linearCodeSourcePMF_nonneg_of_isMDS_of_odd {F V : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Fintype V] (hV : 2 ≤ Fintype.card V)
    {C : TauCeti.LinearCode F V} (hMDS : TauCeti.IsMDS C) (hodd : Odd (Module.finrank F C)) :
    0 ≤ mcgillMMIPMF (linearCodeSourcePMF C) := by
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hMDS.ne_bot
  have hk_pos : 1 ≤ Module.finrank F C := Module.finrank_pos
  obtain ⟨m, hm⟩ := hodd
  have heven : Even (Module.finrank F C - 1) := ⟨m, by omega⟩
  rw [mcgillMMIPMF_linearCodeSourcePMF_of_isMDS hV hMDS, heven.neg_one_pow, one_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))

/-- For an MDS code of even dimension `k`, McGill's MMI is nonpositive (`main.tex:417`). -/
theorem mcgillMMIPMF_linearCodeSourcePMF_nonpos_of_isMDS_of_even {F V : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Fintype V] (hV : 2 ≤ Fintype.card V)
    {C : TauCeti.LinearCode F V} (hMDS : TauCeti.IsMDS C) (heven : Even (Module.finrank F C)) :
    mcgillMMIPMF (linearCodeSourcePMF C) ≤ 0 := by
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hMDS.ne_bot
  have hk_pos : 1 ≤ Module.finrank F C := Module.finrank_pos
  obtain ⟨m, hm⟩ := heven
  have hodd : Odd (Module.finrank F C - 1) := ⟨m - 1, by omega⟩
  rw [mcgillMMIPMF_linearCodeSourcePMF_of_isMDS hV hMDS, hodd.neg_one_pow, neg_one_mul, neg_mul]
  exact neg_nonpos.mpr
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)))

/-- For a proper (`k < n`) MDS code of odd dimension `k`, McGill's MMI is strictly positive
(`main.tex:417`). -/
theorem mcgillMMIPMF_linearCodeSourcePMF_pos_of_isMDS_of_odd {F V : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype V] (hV : 2 ≤ Fintype.card V) {C : TauCeti.LinearCode F V}
    (hMDS : TauCeti.IsMDS C) (hodd : Odd (Module.finrank F C))
    (hkn : Module.finrank F C < Fintype.card V) :
    0 < mcgillMMIPMF (linearCodeSourcePMF C) := by
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hMDS.ne_bot
  have hk_pos : 1 ≤ Module.finrank F C := Module.finrank_pos
  obtain ⟨m, hm⟩ := hodd
  have heven : Even (Module.finrank F C - 1) := ⟨m, by omega⟩
  rw [mcgillMMIPMF_linearCodeSourcePMF_of_isMDS hV hMDS, heven.neg_one_pow, one_mul]
  have hch_pos : (0 : ℝ) < (Nat.choose (Fintype.card V - 2) (Module.finrank F C - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hlog_pos : 0 < Real.log (Fintype.card F) :=
    Real.log_pos (Nat.one_lt_cast.mpr Fintype.one_lt_card)
  exact mul_pos hch_pos hlog_pos

/-- For a proper (`k < n`) MDS code of even dimension `k`, McGill's MMI is strictly negative
(`main.tex:417`). -/
theorem mcgillMMIPMF_linearCodeSourcePMF_neg_of_isMDS_of_even {F V : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype V] (hV : 2 ≤ Fintype.card V) {C : TauCeti.LinearCode F V}
    (hMDS : TauCeti.IsMDS C) (heven : Even (Module.finrank F C))
    (hkn : Module.finrank F C < Fintype.card V) :
    mcgillMMIPMF (linearCodeSourcePMF C) < 0 := by
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hMDS.ne_bot
  have hk_pos : 1 ≤ Module.finrank F C := Module.finrank_pos
  obtain ⟨m, hm⟩ := heven
  have hodd : Odd (Module.finrank F C - 1) := ⟨m - 1, by omega⟩
  rw [mcgillMMIPMF_linearCodeSourcePMF_of_isMDS hV hMDS, hodd.neg_one_pow, neg_one_mul, neg_mul]
  have hch_pos : (0 : ℝ) < (Nat.choose (Fintype.card V - 2) (Module.finrank F C - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hlog_pos : 0 < Real.log (Fintype.card F) :=
    Real.log_pos (Nat.one_lt_cast.mpr Fintype.one_lt_card)
  exact neg_lt_zero.mpr (mul_pos hch_pos hlog_pos)

/-- For any proper (`k < n`) MDS code over a finite field, `|mcgillMMIPMF (linearCodeSourcePMF C)|`
is strictly positive. -/
theorem abs_mcgillMMIPMF_linearCodeSourcePMF_pos_of_isMDS {F V : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype V] (hV : 2 ≤ Fintype.card V) {C : TauCeti.LinearCode F V}
    (hMDS : TauCeti.IsMDS C) (hkn : Module.finrank F C < Fintype.card V) :
    0 < |mcgillMMIPMF (linearCodeSourcePMF C)| := by
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hMDS.ne_bot
  have hk_pos : 1 ≤ Module.finrank F C := Module.finrank_pos
  have hch_pos : (0 : ℝ) < (Nat.choose (Fintype.card V - 2) (Module.finrank F C - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hlog_pos : 0 < Real.log (Fintype.card F) :=
    Real.log_pos (Nat.one_lt_cast.mpr Fintype.one_lt_card)
  rw [mcgillMMIPMF_linearCodeSourcePMF_of_isMDS hV hMDS, abs_mul, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul, abs_of_pos hch_pos, abs_of_pos hlog_pos]
  exact mul_pos hch_pos hlog_pos

/-- Non-vacuity and strict separation witness over any finite field `F`: on `Fin 3`, there exist
an MDS `(3, 2)` code and a non-MDS `(3, 2)` code with strictly smaller `|mcgillMMIPMF|`, as well
as MDS codes realizing both strictly positive (odd `k = 1`) and strictly negative (even `k = 2`)
McGill MMI. -/
theorem exists_mds_strict_abs_mcgillMMI_and_signs (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] :
    (∃ C D : TauCeti.LinearCode F (Fin 3),
      TauCeti.IsMDS C ∧ Module.finrank F D = Module.finrank F C ∧
        |mcgillMMIPMF (linearCodeSourcePMF D)| < |mcgillMMIPMF (linearCodeSourcePMF C)|) ∧
    (∃ C₁ C₂ : TauCeti.LinearCode F (Fin 3),
      TauCeti.IsMDS C₁ ∧ 0 < mcgillMMIPMF (linearCodeSourcePMF C₁) ∧
        TauCeti.IsMDS C₂ ∧ mcgillMMIPMF (linearCodeSourcePMF C₂) < 0) := by
  have hV : 2 ≤ Fintype.card (Fin 3) := by simp
  let C₁ : TauCeti.LinearCode F (Fin 3) := TauCeti.repetitionCode F (Fin 3)
  let C₂ : TauCeti.LinearCode F (Fin 3) := TauCeti.singleParityCheckCode F (Fin 3)
  have hC₁_mds : TauCeti.IsMDS C₁ := TauCeti.isMDS_repetitionCode
  have hC₂_mds : TauCeti.IsMDS C₂ := TauCeti.isMDS_singleParityCheckCode hV
  have hC₁_dim : Module.finrank F C₁ = 1 := TauCeti.finrank_repetitionCode
  have hC₂_dim : Module.finrank F C₂ = 2 := by
    simp [C₂, TauCeti.finrank_singleParityCheckCode]
  have hpos₁ : 0 < mcgillMMIPMF (linearCodeSourcePMF C₁) :=
    mcgillMMIPMF_linearCodeSourcePMF_pos_of_isMDS_of_odd hV hC₁_mds
      (hC₁_dim ▸ odd_one) (by simp [hC₁_dim])
  have hneg₂ : mcgillMMIPMF (linearCodeSourcePMF C₂) < 0 :=
    mcgillMMIPMF_linearCodeSourcePMF_neg_of_isMDS_of_even hV hC₂_mds
      (hC₂_dim ▸ even_two) (by simp [hC₂_dim])
  have habs₂ : 0 < |mcgillMMIPMF (linearCodeSourcePMF C₂)| :=
    abs_mcgillMMIPMF_linearCodeSourcePMF_pos_of_isMDS hV hC₂_mds (by simp [hC₂_dim])
  let G : Matrix (Fin 2) (Fin 3) F := Matrix.of fun r i ↦ if r.val = i.val then 1 else 0
  let D : TauCeti.LinearCode F (Fin 3) := G.generatedBy
  have hG : D.IsGeneratorMatrix G := Matrix.isGeneratorMatrix_generatedBy G
  have hli : LinearIndependent F G.row := by
    rw [Fintype.linearIndependent_iff]
    intro a ha r
    have h := congrFun ha ⟨r.val, by omega⟩
    fin_cases r <;> simpa [G, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ] using h
  have hD_dim : Module.finrank F D = Module.finrank F C₂ := by
    have hcard :=
      TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
    rw [Fintype.card_fin] at hcard; rw [← hcard, hC₂_dim]
  have hD_ne : D ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot, hC₂_dim] at hD_dim
    omega
  have hloop : G.colMatroid.IsLoop (2 : Fin 3) := by
    rw [← Matroid.singleton_dep, Matroid.dep_iff, G.colMatroid_ground]
    refine ⟨?_, Set.subset_univ _⟩
    rw [G.colMatroid_indep_iff, linearIndependent_unique_iff, not_not]
    ext r
    fin_cases r <;> simp [G]
  have hD_zero : mcgillMMIPMF (linearCodeSourcePMF D) = 0 := by
    rw [mcgillMMIPMF_linearCodeSourcePMF_eq_crapoBeta hD_ne hG hli, hloop.crapoBeta_eq_zero,
      Int.cast_zero, mul_zero, zero_mul]
  exact ⟨⟨C₂, D, hC₂_mds, hD_dim, by simpa [hD_zero] using habs₂⟩,
    ⟨C₁, C₂, hC₁_mds, hpos₁, hC₂_mds, hneg₂⟩⟩

end Prop2Maximization

end Papers.arxiv_2512_18025

end
