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

public import Papers.arxiv_2512_18025.Defs
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.TotalCorrelation
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

/-!
# Reed–Solomon Secret Key Agreement Scheme and Statistical Security

Formalization of `(n, k)` Reed–Solomon secret-sharing setups, threshold Lagrange reconstruction,
`(k - 1)`-share uniformity/bijectivity, masked RS views (`Theorem 1`), and the 1-round operational
`SKAProtocol` (`uniqueShareRSSKA`) over correlated dealer masks (`dealerMaskSourcePMF`).

## Main declarations

* `Papers.arxiv_2512_18025.exists_rsEncoding_of_card_le`, `RSEncoding.decodeSecret`,
  `RSEncoding.eval_sub_eq_zero_of_encode_eq`, `RSEncoding.decodeSecret_encode`.
* `Papers.arxiv_2512_18025.RSEncoding.encodeRestrict_bijective`,
  `RSEncoding.encodeRestrict_map_uniform`: `(k - 1)`-share bijectivity and uniform marginals.
* `Papers.arxiv_2512_18025.maskedRSViewPMF`, `sharedShareRSViewPMF`,
  `theorem1_maskedRSSKA_indep_and_uniform`, `theorem1_sharedShareRSSKA_indep_and_uniform`.
* `Papers.arxiv_2512_18025.dealerMaskSourcePMF`, `exists_uniqueShare_alloc`, `uniqueShareRSSKA`,
  `uniqueShareRSSKA_recoverErrorProb`, `uniqueShareRSSKA_secrecyGap`.

## Source correspondence

* `main.tex` (`arXiv:2512.18025v1`): Def. 5 (`183–201`), Sec. 4 (`234–258`, Alg. 1), Theorem 1
  (`260–268`, `239`).

## Formalization Notes
None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Polynomial
open InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2512_18025

/-! ### 1. Existence, Threshold Reconstruction, and `(k - 1)`-Share Uniformity -/

section ReedSolomonThreshold

/-- For any finite field `F` and parameters `1 ≤ k ≤ n ≤ |F| - 1`, there exists an `(n, k)`
Reed–Solomon encoding setup over `F`. -/
theorem exists_rsEncoding_of_card_le {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hnq : n ≤ Fintype.card F - 1) :
    Nonempty (RSEncoding F n k) := by
  classical
  have hle : Fintype.card (Fin n) ≤ Fintype.card Fˣ := by simpa [Fintype.card_units] using hnq
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
  exact ⟨⟨hk1, hkn, f, f.injective, fun _ ↦ 1⟩⟩

namespace RSEncoding

/-- Evaluating `messagePoly k s a` at `0` recovers the secret `s`. -/
theorem eval_messagePoly_zero {F : Type*} [Field F] (k : ℕ) (s : F) (a : Fin (k - 1) → F) :
    (messagePoly k s a).eval 0 = s := by
  simp [eval_messagePoly]

/-- If two Reed–Solomon encodings `S.encode s₁ a₁` and `S.encode s₂ a₂` agree on a subset
`T : Finset (Fin n)` of size at least `k`, then their secrets and padding vectors coincide. -/
theorem eval_sub_eq_zero_of_encode_eq {F : Type*} [Field F] {n k : ℕ} (S : RSEncoding F n k)
    {T : Finset (Fin n)} (hT : k ≤ T.card) {s₁ s₂ : F} {a₁ a₂ : Fin (k - 1) → F}
    (heq : ∀ i ∈ T, S.encode s₁ a₁ i = S.encode s₂ a₂ i) :
    s₁ = s₂ ∧ a₁ = a₂ := by
  let f : F[X] := messagePoly k s₁ a₁ - messagePoly k s₂ a₂
  have hf_deg : f.degree < (T.card : WithBot ℕ) :=
    (Polynomial.mem_degreeLT.mp (Submodule.sub_mem _ (messagePoly_mem_degreeLT S.hk1 s₁ a₁)
      (messagePoly_mem_degreeLT S.hk1 s₂ a₂))).trans_le (Nat.cast_le.mpr hT)
  have hf_zero : f = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero T
      S.evalPts_injective.injOn hf_deg fun i hi ↦ ?_
    have hvi : (S.v i : F) * (messagePoly k s₁ a₁).eval (S.evalPts i) =
        (S.v i : F) * (messagePoly k s₂ a₂).eval (S.evalPts i) := by
      simpa only [encode_def] using heq i hi
    simp [f, mul_left_cancel₀ (S.v i).ne_zero hvi]
  have hpoly : messagePoly k s₁ a₁ = messagePoly k s₂ a₂ := sub_eq_zero.mp hf_zero
  exact ⟨by simpa using congrArg (fun p : F[X] ↦ p.coeff 0) hpoly,
    funext fun j ↦ by simpa using congrArg (fun p : F[X] ↦ p.coeff (j.val + 1)) hpoly⟩

/-- Threshold Reed–Solomon secret decoder on `T : Finset (Fin n)` via Lagrange interpolation
evaluated at `0`. -/
def decodeSecret {F : Type*} [Field F] {n k : ℕ} (S : RSEncoding F n k)
    (T : Finset (Fin n)) (y : T → F) : F :=
  (Lagrange.interpolate T S.evalPts
    (fun i ↦ if hi : i ∈ T then (↑(S.v i)⁻¹ : F) * y ⟨i, hi⟩ else 0)).eval 0

/-- Definitional unfolding of `RSEncoding.decodeSecret`. -/
theorem decodeSecret_def {F : Type*} [Field F] {n k : ℕ} (S : RSEncoding F n k)
    (T : Finset (Fin n)) (y : T → F) :
    S.decodeSecret T y =
      (Lagrange.interpolate T S.evalPts
        (fun i ↦ if hi : i ∈ T then (↑(S.v i)⁻¹ : F) * y ⟨i, hi⟩ else 0)).eval 0 := by
  rfl

/-- Threshold reconstruction correctness: for any `T : Finset (Fin n)` with `k ≤ T.card`,
`S.decodeSecret T` recovers `s` from the restricted shares `fun t : T ↦ S.encode s a t.1`. -/
@[simp]
theorem decodeSecret_encode {F : Type*} [Field F] {n k : ℕ} (S : RSEncoding F n k)
    {T : Finset (Fin n)} (hT : k ≤ T.card) (s : F) (a : Fin (k - 1) → F) :
    S.decodeSecret T (fun t ↦ S.encode s a t.1) = s := by
  let g : Fin n → F := fun i ↦ if hi : i ∈ T then (↑(S.v i)⁻¹ : F) * S.encode s a i else 0
  have hdeg : (messagePoly k s a).degree < (T.card : WithBot ℕ) :=
    (Polynomial.mem_degreeLT.mp (messagePoly_mem_degreeLT S.hk1 s a)).trans_le
      (Nat.cast_le.mpr hT)
  have heval : ∀ i ∈ T, (messagePoly k s a).eval (S.evalPts i) = g i := fun i hi ↦ by
    simp only [g, hi, ↓reduceDIte, encode_def, ← mul_assoc, Units.inv_mul, one_mul]
  rw [decodeSecret_def, ← Lagrange.eq_interpolate_of_eval_eq g S.evalPts_injective.injOn hdeg heval,
    eval_messagePoly_zero]

private def restrictLinearMap {F : Type*} [Field F] {n k : ℕ} (S : RSEncoding F n k)
    (J : Finset (Fin n)) : (Fin (k - 1) → F) →ₗ[F] (J → F) where
  toFun a j := S.encode 0 a j.1
  map_add' a b := by
    ext j; simp [encode_def, eval_messagePoly, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c a := by
    ext j; simp [encode_def, eval_messagePoly, mul_assoc, ← Finset.mul_sum, mul_left_comm]

/-- For any subset `J : Finset (Fin n)` of size `k - 1` and fixed secret `s : F`, the restriction
map `a ↦ (S.encode s a j)_{j ∈ J}` from `Fin (k - 1) → F` to `J → F` is bijective. -/
theorem encodeRestrict_bijective {F : Type*} [Field F] {n k : ℕ} (S : RSEncoding F n k)
    {J : Finset (Fin n)} (hJ : J.card = k - 1) (s : F) :
    Function.Bijective (fun (a : Fin (k - 1) → F) (j : J) ↦ S.encode s a j.1) := by
  classical
  let L := S.restrictLinearMap J
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]; intro a ha
    let P : Finset F := insert 0 (J.image S.evalPts)
    have h0_not : (0 : F) ∉ J.image S.evalPts := by
      rintro hmem; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem; exact S.evalPts_ne_zero i hi
    have hP_card : P.card = k := by
      rw [Finset.card_insert_of_notMem h0_not,
        Finset.card_image_of_injective J S.evalPts_injective, hJ]; have hk1 := S.hk1; omega
    have hf_deg : (messagePoly k 0 a).degree < (P.card : WithBot ℕ) := by
      rw [hP_card]; exact Polynomial.mem_degreeLT.mp (messagePoly_mem_degreeLT S.hk1 0 a)
    have hf_zero : messagePoly k 0 a = 0 := by
      refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero P hf_deg fun x hx ↦ ?_
      rcases Finset.mem_insert.mp hx with rfl | hxJ
      · exact eval_messagePoly_zero k 0 a
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxJ
        have hLi : (S.v i : F) * (messagePoly k 0 a).eval (S.evalPts i) = 0 := by
          simpa only [L, restrictLinearMap, LinearMap.coe_mk, AddHom.coe_mk, encode_def,
            Pi.zero_apply] using congrFun ha ⟨i, hi⟩
        exact (Units.mul_right_eq_zero (S.v i)).mp hLi
    ext j; simpa using congrArg (fun p : F[X] ↦ p.coeff (j.val + 1)) hf_zero
  have hfin : Module.finrank F (Fin (k - 1) → F) = Module.finrank F (J → F) := by
    rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hJ]
  have hbij : Function.Bijective L :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  have hdecomp : (fun (a : Fin (k - 1) → F) (j : J) ↦ S.encode s a j.1) =
      (fun y : J → F ↦ (fun j : J ↦ S.encode s 0 j.1) + y) ∘ L := by
    ext a j; simp [L, restrictLinearMap, encode_def, mul_add]
  rw [hdecomp]
  exact (Equiv.addLeft (fun j : J ↦ S.encode s 0 j.1)).bijective.comp hbij

end RSEncoding

end ReedSolomonThreshold

/-! ### 2. `PMF` Uniform-Pushforward & Product Helpers -/

section PMFHelpers

private lemma map_uniformFintype_of_bijective {A B : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] {f : A → B} (hf : Function.Bijective f) :
    (PMF.uniformFintype A).map f = PMF.uniformFintype B := by
  let e := Equiv.ofBijective f hf
  have hcard : Fintype.card A = Fintype.card B := Fintype.card_of_bijective hf
  ext b
  rw [PMF.map_apply, PMF.uniformFintype_apply, tsum_eq_single (e.symm b)]
  · have hb : f (e.symm b) = b := e.apply_symm_apply b
    simp only [hb, ↓reduceIte, PMF.uniformFintype_apply, hcard]
  · intro a ha
    have hne : b ≠ f a := fun h ↦ ha (by rw [← e.symm_apply_apply a]; exact congrArg e.symm h.symm)
    simp [hne]

private lemma map_uniformFintype_comp_embedding {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [Nonempty γ] (ι : α ↪ β) :
    (PMF.uniformFintype (β → γ)).map (fun f (a : α) ↦ f (ι a)) =
      PMF.uniformFintype (α → γ) := by
  let Z := {b : β // b ∉ Set.range ι} → γ
  let _ : DecidablePred (· ∈ Set.range ι) := Classical.decPred _
  let e : (β → γ) ≃ (α → γ) × Z :=
    { toFun := fun f ↦ (fun a ↦ f (ι a), fun b ↦ f b.1)
      invFun := fun p b ↦ if hb : ∃ a, ι a = b then p.1 hb.choose else p.2 ⟨b, hb⟩
      left_inv := fun f ↦ funext fun b ↦ by
        by_cases hb : ∃ a, ι a = b <;> simp only [hb, ↓reduceDIte]
        exact congrArg f hb.choose_spec
      right_inv := fun ⟨y, z⟩ ↦ Prod.ext
        (funext fun a ↦ by
          have hb : ∃ a', ι a' = ι a := ⟨a, rfl⟩
          simp only [hb, ↓reduceDIte]; exact congrArg y (ι.injective hb.choose_spec))
        (funext fun ⟨b, hb⟩ ↦ by simp only [show ¬ ∃ a, ι a = b from hb, ↓reduceDIte]) }
  have hcard : Fintype.card (β → γ) = Fintype.card (α → γ) * Fintype.card Z := by
    rw [← Fintype.card_prod]; exact Fintype.card_congr e
  have hyz : ∀ (y' : α → γ) (z : Z), (fun a ↦ e.symm (y', z) (ι a)) = y' :=
    fun y' z ↦ congrArg Prod.fst (e.apply_symm_apply (y', z))
  ext y
  simp_rw [PMF.map_apply, PMF.uniformFintype_apply]
  rw [hcard, Nat.cast_mul, ← e.symm.tsum_eq, _root_.tsum_prod', tsum_eq_single y]
  · simp_rw [hyz]
    simp only [↓reduceIte, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
    rw [mul_left_comm, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), mul_one]
  · intro y' hy'; refine tsum_eq_zero_iff.mpr fun z ↦ ?_
    split_ifs with h
    · exact absurd (h.trans (hyz y' z)) hy'.symm
    · rfl

private lemma pmf_prod_map {α β γ δ : Type*} (p : PMF α) (q : PMF β) (f : α → γ) (g : β → δ) :
    (p.prod q).map (Prod.map f g) = (p.map f).prod (q.map g) := by
  classical
  ext ⟨c, d⟩
  rw [PMF.map_apply, PMF.prod_apply, PMF.map_apply, PMF.map_apply, _root_.tsum_prod',
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a ↦ ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun b ↦ by by_cases hfc : c = f a <;> by_cases hgd : d = g b <;> simp [hfc, hgd]

private lemma pmf_prod_bind {α β γ : Type*} (p : PMF α) (q : PMF β) (g : α × β → PMF γ) :
    (p.prod q).bind g = p.bind fun a ↦ q.bind fun b ↦ g (a, b) := by
  ext c; rw [PMF.bind_apply, PMF.bind_apply, _root_.tsum_prod']
  refine tsum_congr fun a ↦ ?_
  rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun b ↦ by rw [PMF.prod_apply, mul_assoc]

private lemma pmf_bind_map_comm {α β γ : Type*} (p : PMF α) (q : PMF β) (f : α → β → γ) :
    (p.bind fun a ↦ q.map (f a)) = q.bind fun b ↦ p.map fun a ↦ f a b :=
  PMF.bind_comm p q fun a b ↦ PMF.pure (f a b)

private lemma pmf_prod_map_snd {X Y : Type*} (p : PMF X) (q : PMF Y) :
    (p.prod q).map Prod.snd = q := by
  classical
  ext y; rw [PMF.map_apply, _root_.tsum_prod']
  have hinner : ∀ x : X, (∑' b : Y, if y = b then p.prod q (x, b) else 0) = p x * q y :=
    fun x ↦ by rw [tsum_eq_single y (fun b hb ↦ by simp [hb.symm])]; simp
  simp_rw [hinner, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private lemma pmf_sum_toReal_eq_one {X : Type*} [Fintype X] (p : PMF X) :
    ∑ x : X, (p x).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x,
    show (∑ x : X, p x) = ∑' x : X, p x from (tsum_fintype _).symm, p.tsum_coe, ENNReal.toReal_one]

private lemma pmfShannonEntropyReal_prod {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (q : PMF Y) :
    pmfShannonEntropyReal (p.prod q) = pmfShannonEntropyReal p + pmfShannonEntropyReal q := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
  simp_rw [PMF.prod_apply, ENNReal.toReal_mul, Real.negMulLog_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul, pmf_sum_toReal_eq_one q, one_mul]
  congr 1; simp_rw [← Finset.mul_sum, ← Finset.sum_mul, pmf_sum_toReal_eq_one p, one_mul]; rfl

private lemma pmfCondEntropyReal_prod {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (q : PMF Y) :
    pmfCondEntropyReal (p.prod q) = pmfShannonEntropyReal p := by
  rw [pmfCondEntropyReal_def, pmfShannonEntropyReal_prod, pmf_prod_map_snd, add_sub_cancel_right]

private lemma pmf_toMeasure_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (p : PMF X) (q : PMF Y) :
    (p.prod q).toMeasure = p.toMeasure.prod q.toMeasure := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [PMF.toMeasure_apply _ (hs.prod ht), PMF.toMeasure_apply _ hs, PMF.toMeasure_apply _ ht,
    _root_.tsum_prod', ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x ↦ ?_; rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun y ↦ by
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ t <;> simp [hx, hy, PMF.prod_apply]

private lemma mutualInfoRV_fst_snd_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (p : PMF X) (q : PMF Y) :
    mutualInfoRV (Prod.fst : X × Y → X) Prod.snd (p.prod q).toMeasure = 0 := by
  rw [mutualInfoRV_def, pmf_toMeasure_prod,
    show (p.toMeasure.prod q.toMeasure).map (fun z : X × Y ↦ (z.1, z.2)) =
      p.toMeasure.prod q.toMeasure from Measure.map_id, mutualInfo_prod]

end PMFHelpers

namespace RSEncoding

/-- For any subset `J : Finset (Fin n)` of cardinality at most `k - 1` and any fixed secret
`s : F`, pushing forward the uniform pad distribution on `Fin (k - 1) → F` along the share
restriction map `a ↦ (S.encode s a j)_{j ∈ J}` produces the uniform distribution on `J → F`. -/
theorem encodeRestrict_map_uniform {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (S : RSEncoding F n k) {J : Finset (Fin n)} (hJ : J.card ≤ k - 1) (s : F) :
    (PMF.uniformFintype (Fin (k - 1) → F)).map (fun a (j : J) ↦ S.encode s a j.1) =
      PMF.uniformFintype (J → F) := by
  have hk_card : k - 1 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact (Nat.sub_le k 1).trans S.hkn
  obtain ⟨K, hJK, hK⟩ := Finset.exists_superset_card_eq hJ hk_card
  let gK : (Fin (k - 1) → F) → (K → F) := fun a j ↦ S.encode s a j.1
  let ι : J ↪ K := ⟨fun j ↦ ⟨j.1, hJK j.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hcomp : (fun a (j : J) ↦ S.encode s a j.1) = (fun (y : K → F) j ↦ y (ι j)) ∘ gK := rfl
  rw [hcomp, ← PMF.map_comp, map_uniformFintype_of_bijective (S.encodeRestrict_bijective hK s)]
  exact map_uniformFintype_comp_embedding ι

end RSEncoding

/-! ### 3. Masked Reed–Solomon Views and Statistical Secrecy (`Theorem 1`) -/

section Theorem1

private lemma bind_uniform_maskedView_eq_prod {F M : Type*} [Field F] [Fintype F]
    [Fintype M] [DecidableEq M] {n k : ℕ} (S : RSEncoding F n k) (P_s : PMF F)
    {J : Finset (Fin n)} (hJ : J.card ≤ k - 1) (f : F → (Fin (k - 1) → F) → M → F) :
    (P_s.bind fun s ↦
      (PMF.uniformFintype (Fin (k - 1) → F)).bind fun a ↦
        (PMF.uniformFintype (M → F)).map fun r ↦
          (s, (fun i ↦ f s a i + r i, fun j : J ↦ S.encode s a j.1))) =
      P_s.prod (PMF.uniformFintype ((M → F) × (J → F))) := by
  classical
  ext ⟨s₀, ⟨e₀, z₀⟩⟩
  rw [PMF.prod_apply, PMF.bind_apply]
  have houter : ∀ s : F, P_s s *
        (((PMF.uniformFintype (Fin (k - 1) → F)).bind fun a ↦
          (PMF.uniformFintype (M → F)).map fun r ↦
            (s, (fun i ↦ f s a i + r i, fun j : J ↦ S.encode s a j.1))) (s₀, (e₀, z₀))) =
      if s = s₀ then P_s s₀ * (PMF.uniformFintype ((M → F) × (J → F))) (e₀, z₀) else 0 := by
    intro s; by_cases hs : s = s₀
    · subst hs; simp only [↓reduceIte]; congr 1; rw [PMF.bind_apply]
      have hinner : ∀ a : Fin (k - 1) → F, PMF.uniformFintype (Fin (k - 1) → F) a *
            ((PMF.uniformFintype (M → F)).map fun r ↦
              (s, (fun i ↦ f s a i + r i, fun j : J ↦ S.encode s a j.1))) (s, (e₀, z₀)) =
          (if z₀ = (fun j : J ↦ S.encode s a j.1) then
              PMF.uniformFintype (Fin (k - 1) → F) a else 0) *
            (Fintype.card (M → F) : ℝ≥0∞)⁻¹ := fun a ↦ by
        rw [PMF.map_apply, tsum_eq_single (fun i ↦ e₀ i - f s a i)]
        · by_cases hz : z₀ = (fun j : J ↦ S.encode s a j.1) <;>
            simp [hz, PMF.uniformFintype_apply]
        · intro r hr; split_ifs with h
          · exact absurd (funext fun i ↦
              eq_sub_of_add_eq' (congrFun (congrArg Prod.fst (congrArg Prod.snd h)) i).symm) hr
          · rfl
      simp_rw [hinner, ENNReal.tsum_mul_right]
      have hmap_a : (∑' a : Fin (k - 1) → F, if z₀ = (fun j : J ↦ S.encode s a j.1) then
            PMF.uniformFintype (Fin (k - 1) → F) a else 0) =
          (Fintype.card (J → F) : ℝ≥0∞)⁻¹ := by
        rw [← PMF.uniformFintype_apply (X := J → F) z₀, ← S.encodeRestrict_map_uniform hJ s,
          PMF.map_apply]
        exact tsum_congr fun a ↦ by split_ifs <;> rfl
      rw [hmap_a, PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul,
        ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
        mul_comm (Fintype.card (J → F) : ℝ≥0∞)⁻¹ _]
    · simp only [hs, ↓reduceIte, PMF.bind_apply]
      refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun a ↦ ?_)
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun r ↦ ?_, mul_zero]
      split_ifs with h
      · exact absurd (congrArg Prod.fst h).symm hs
      · rfl
  simp_rw [houter]; rw [tsum_eq_single s₀ (fun s hs ↦ by simp [hs])]; simp

/-- Joint distribution `(s, (e, z_J))` observed by an eavesdropper in the unique-share masked
Reed–Solomon SKA scheme (`e_i = z_i + r_i` for `i : Fin n`, plus public `z_J`). -/
def maskedRSViewPMF {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (S : RSEncoding F n k) (P_s : PMF F) (J : Finset (Fin n)) :
    PMF (F × ((Fin n → F) × (J → F))) :=
  P_s.bind fun s ↦ (PMF.uniformFintype (Fin (k - 1) → F)).bind fun a ↦
    (PMF.uniformFintype (Fin n → F)).map fun r ↦
      (s, (fun i ↦ S.encode s a i + r i, fun j : J ↦ S.encode s a j.1))

/-- Definitional unfolding of `maskedRSViewPMF`. -/
theorem maskedRSViewPMF_def {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (S : RSEncoding F n k) (P_s : PMF F) (J : Finset (Fin n)) :
    maskedRSViewPMF S P_s J = P_s.bind fun s ↦ (PMF.uniformFintype (Fin (k - 1) → F)).bind fun a ↦
      (PMF.uniformFintype (Fin n → F)).map fun r ↦
        (s, (fun i ↦ S.encode s a i + r i, fun j : J ↦ S.encode s a j.1)) := by
  rfl

/-- Joint distribution `(s, (e, z_J))` observed by an eavesdropper in the shared-codeword
masked Reed–Solomon SKA variant (`e_i = z_{i₀} + r_i` for common `i₀ : Fin n`, plus `z_J`). -/
def sharedShareRSViewPMF {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (S : RSEncoding F n k) (P_s : PMF F) (J : Finset (Fin n)) (i₀ : Fin n) :
    PMF (F × ((Fin n → F) × (J → F))) :=
  P_s.bind fun s ↦ (PMF.uniformFintype (Fin (k - 1) → F)).bind fun a ↦
    (PMF.uniformFintype (Fin n → F)).map fun r ↦
      (s, (fun i ↦ S.encode s a i₀ + r i, fun j : J ↦ S.encode s a j.1))

/-- Definitional unfolding of `sharedShareRSViewPMF`. -/
theorem sharedShareRSViewPMF_def {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (S : RSEncoding F n k) (P_s : PMF F) (J : Finset (Fin n)) (i₀ : Fin n) :
    sharedShareRSViewPMF S P_s J i₀ = P_s.bind fun s ↦
      (PMF.uniformFintype (Fin (k - 1) → F)).bind fun a ↦
        (PMF.uniformFintype (Fin n → F)).map fun r ↦
          (s, (fun i ↦ S.encode s a i₀ + r i, fun j : J ↦ S.encode s a j.1)) := by
  rfl

/-- Product decomposition of `maskedRSViewPMF` for `J.card ≤ k - 1`. -/
theorem maskedRSViewPMF_eq_prod {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (S : RSEncoding F n k) (P_s : PMF F) {J : Finset (Fin n)} (hJ : J.card ≤ k - 1) :
    maskedRSViewPMF S P_s J = P_s.prod (PMF.uniformFintype ((Fin n → F) × (J → F))) :=
  bind_uniform_maskedView_eq_prod S P_s hJ (fun s a i ↦ S.encode s a i)

/-- Product decomposition of `sharedShareRSViewPMF` for `J.card ≤ k - 1`. -/
theorem sharedShareRSViewPMF_eq_prod {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (S : RSEncoding F n k) (P_s : PMF F) {J : Finset (Fin n)} (hJ : J.card ≤ k - 1)
    (i₀ : Fin n) :
    sharedShareRSViewPMF S P_s J i₀ = P_s.prod (PMF.uniformFintype ((Fin n → F) × (J → F))) :=
  bind_uniform_maskedView_eq_prod S P_s hJ (fun s a _ ↦ S.encode s a i₀)

private lemma theorem1_of_eq_prod {F Y : Type*} [Fintype F] [Nonempty F] [MeasurableSpace F]
    [Fintype Y] [MeasurableSpace Y]
    (view : PMF F → PMF (F × Y)) (q : PMF Y) (hprod : ∀ P_s : PMF F, view P_s = P_s.prod q)
    (P_s : PMF F) :
    view P_s = P_s.prod q ∧ mutualInfoRV Prod.fst Prod.snd (view P_s).toMeasure = 0 ∧
      pmfCondEntropyReal (view (PMF.uniformFintype F)) = Real.log (Fintype.card F) := by
  refine ⟨hprod P_s, ?_, ?_⟩
  · rw [hprod P_s]; exact mutualInfoRV_fst_snd_prod P_s q
  · rw [hprod (PMF.uniformFintype F), pmfCondEntropyReal_prod,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype F)).mpr rfl]

/-- Statistical independence and zero conditional entropy loss for the unique-share masked
Reed–Solomon view (`Theorem 1`, `main.tex:260–268`). -/
theorem theorem1_maskedRSSKA_indep_and_uniform {F : Type*} [Field F] [Fintype F]
    [MeasurableSpace F] {n k : ℕ} (S : RSEncoding F n k) (P_s : PMF F)
    {J : Finset (Fin n)} (hJ : J.card ≤ k - 1) :
    maskedRSViewPMF S P_s J = P_s.prod (PMF.uniformFintype ((Fin n → F) × (J → F))) ∧
      mutualInfoRV Prod.fst Prod.snd (maskedRSViewPMF S P_s J).toMeasure = 0 ∧
      pmfCondEntropyReal (maskedRSViewPMF S (PMF.uniformFintype F) J) =
        Real.log (Fintype.card F) :=
  theorem1_of_eq_prod (fun P ↦ maskedRSViewPMF S P J) _ (fun P ↦ maskedRSViewPMF_eq_prod S P hJ)
    P_s

/-- Under `maskedRSViewPMF`, the secret `s` and eavesdropper view `(e, z_J)` are statistically
independent whenever `J.card ≤ k - 1`. -/
theorem maskedRSViewPMF_indepFun {F : Type*} [Field F] [Fintype F] [MeasurableSpace F]
    {n k : ℕ} (S : RSEncoding F n k) (P_s : PMF F) {J : Finset (Fin n)} (hJ : J.card ≤ k - 1) :
    Prod.fst ⟂ᵢ[(maskedRSViewPMF S P_s J).toMeasure] Prod.snd := by
  rw [← mutualInfoRV_eq_zero_iff_indepFun measurable_fst.aemeasurable measurable_snd.aemeasurable]
  exact (theorem1_maskedRSSKA_indep_and_uniform S P_s hJ).2.1

/-- Statistical independence and zero conditional entropy loss for the shared-codeword masked
Reed–Solomon view (`main.tex:239`). -/
theorem theorem1_sharedShareRSSKA_indep_and_uniform {F : Type*} [Field F] [Fintype F]
    [MeasurableSpace F] {n k : ℕ} (S : RSEncoding F n k) (P_s : PMF F)
    {J : Finset (Fin n)} (hJ : J.card ≤ k - 1) (i₀ : Fin n) :
    sharedShareRSViewPMF S P_s J i₀ = P_s.prod (PMF.uniformFintype ((Fin n → F) × (J → F))) ∧
      mutualInfoRV Prod.fst Prod.snd (sharedShareRSViewPMF S P_s J i₀).toMeasure = 0 ∧
      pmfCondEntropyReal (sharedShareRSViewPMF S (PMF.uniformFintype F) J i₀) =
        Real.log (Fintype.card F) :=
  theorem1_of_eq_prod (fun P ↦ sharedShareRSViewPMF S P J i₀) _
    (fun P ↦ sharedShareRSViewPMF_eq_prod S P hJ i₀) P_s

end Theorem1

/-! ### 4. Operational 1-Round Unique-Share Reed–Solomon SKA Protocol -/

section OperationalProtocol

universe u

/-- Scoped `Fintype` instance for the dealer-vs-terminal source alphabet
`Option.elim w A (fun _ ↦ B)`. -/
scoped instance instFintypeOptionElim {V : Type*} {A B : Type u} [Fintype A] [Fintype B]
    (w : Option V) : Fintype (Option.elim w A (fun _ ↦ B)) :=
  match w with
  | none => (inferInstance : Fintype A)
  | some _ => (inferInstance : Fintype B)

/-- Dealer-terminal mask profile assigning the full mask vector `r : V → F` to the dealer
`none` and coordinate `r i` to each terminal `some i`. -/
def dealerMaskProfile {V F : Type u} (r : V → F) (w : Option V) :
    Option.elim w (V → F) (fun _ ↦ F) :=
  match w with
  | none => r
  | some i => r i

/-- Evaluation of `dealerMaskProfile` at the dealer `none`. -/
@[simp]
theorem dealerMaskProfile_none {V F : Type u} (r : V → F) :
    dealerMaskProfile r none = r := by
  rfl

/-- Evaluation of `dealerMaskProfile` at terminal `some i`. -/
@[simp]
theorem dealerMaskProfile_some {V F : Type u} (r : V → F) (i : V) :
    dealerMaskProfile r (some i) = r i := by
  rfl

/-- Correlated source distribution for the dealer-mask Reed–Solomon SKA protocol: a uniform
random mask vector `r : V → F` is held in full by the dealer `none` and observed coordinatewise
by each terminal `some i` as `r i`. -/
def dealerMaskSourcePMF (V F : Type u) [Fintype V] [DecidableEq V] [Field F] [Fintype F] :
    PMF (∀ w : Option V, Option.elim w (V → F) (fun _ ↦ F)) :=
  (PMF.uniformFintype (V → F)).map dealerMaskProfile

/-- Definitional unfolding of `dealerMaskSourcePMF`. -/
theorem dealerMaskSourcePMF_def (V F : Type u) [Fintype V] [DecidableEq V] [Field F]
    [Fintype F] :
    dealerMaskSourcePMF V F = (PMF.uniformFintype (V → F)).map dealerMaskProfile := by
  rfl

private lemma dealerMaskSourcePMF_apply_eq_zero_of_ne {V F : Type u} [Fintype V] [DecidableEq V]
    [Field F] [Fintype F] {z : ∀ w : Option V, Option.elim w (V → F) (fun _ ↦ F)}
    {i : V} (hne : z (some i) ≠ z none i) :
    dealerMaskSourcePMF V F z = 0 := by
  rw [dealerMaskSourcePMF_def, PMF.map_apply, tsum_eq_zero_iff]
  intro r; split_ifs with h
  · have h1 : z (some i) = r i := by simpa using congrFun h (some i)
    have h2 : z none i = r i := by simpa using congrArg (fun f : V → F ↦ f i) (congrFun h none)
    exact absurd (h1.trans h2.symm) hne
  · rfl

/-- Whenever `Fintype.card V + (k - 1) ≤ n`, there exist an injective share assignment
`ι : V ↪ Fin n` and a disjoint `(k - 1)`-element public share set `J : Finset (Fin n)`. -/
theorem exists_uniqueShare_alloc {V : Type*} [Fintype V] {n k : ℕ}
    (hcard : Fintype.card V + (k - 1) ≤ n) :
    ∃ (ι : V ↪ Fin n) (J : Finset (Fin n)), J.card = k - 1 ∧ ∀ v : V, ι v ∉ J := by
  let e := Fintype.equivFin V
  let ι : V ↪ Fin n :=
    ⟨fun v ↦ ⟨(e v).val, by omega⟩, fun _ _ h ↦ e.injective (Fin.ext (Fin.mk.inj h))⟩
  let g : Fin (k - 1) → Fin n := fun j ↦ ⟨Fintype.card V + j.val, by omega⟩
  have hg : Function.Injective g := fun _ _ h ↦
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  refine ⟨ι, Finset.univ.image g, ?_, fun v hv ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
  · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
    have he : (e v).val < Fintype.card V := (e v).isLt
    have hv' : Fintype.card V + j.val = (e v).val := congrArg Fin.val hj
    omega

/-- Explicit 1-round operational `SKAProtocol` implementing the unique-share Reed–Solomon key
agreement scheme over `Option V` (`\label{mdsska}`, Algorithm 1). -/
def uniqueShareRSSKA {V F : Type u} [Fintype V] [DecidableEq V] [Field F] [Fintype F]
    {n k : ℕ} (S : RSEncoding F n k) (ι : V ↪ Fin n) (J : Finset (Fin n)) :
    SKAProtocol (Option V) (fun w ↦ Option.elim w (V → F) (fun _ ↦ F)) 1 :=
  let eSA := Fintype.equivFin (F × (Fin (k - 1) → F))
  let eF := Fintype.equivFin F
  let eMsg := Fintype.equivFin ((V → F) × (J → F))
  { uCard := fun | none => Fintype.card (F × (Fin (k - 1) → F)) | some _ => 1
    randPMF := fun
      | none =>
        let _ : Nonempty (Fin (Fintype.card (F × (Fin (k - 1) → F)))) :=
          Fin.pos_iff_nonempty.mp Fintype.card_pos
        PMF.uniformFintype (Fin (Fintype.card (F × (Fin (k - 1) → F))))
      | some _ => PMF.uniformFintype (Fin 1)
    rounds := 1
    msgCard := fun _ ↦ Fintype.card ((V → F) × (J → F))
    speaker := fun _ ↦ none
    msgFn := fun _ z_dealer u_dealer _ ↦
      let sa := eSA.symm u_dealer
      eMsg (fun i ↦ S.encode sa.1 sa.2 (ι i) + z_dealer 0 i, fun j : J ↦ S.encode sa.1 sa.2 j.1)
    keyCard := Fintype.card F
    keyFn := fun _ rand ↦ eF (eSA.symm (rand none)).1
    dec := fun
      | none => fun _ u_dealer _ ↦ eF (eSA.symm u_dealer).1
      | some i => fun z_i _ tr ↦
        let msg := eMsg.symm (tr 0); let z0 : F := z_i 0
        let y : ↥(insert (ι i) J) → F := fun t ↦
          if ht : t.1 = ι i then msg.1 i - z0
          else msg.2 ⟨t.1, (Finset.mem_insert.mp t.2).resolve_left ht⟩
        eF (S.decodeSecret (insert (ι i) J) y) }

/-- Key alphabet cardinality of `uniqueShareRSSKA` equals `Fintype.card F`. -/
@[simp]
theorem uniqueShareRSSKA_keyCard {V F : Type u} [Fintype V] [DecidableEq V] [Field F] [Fintype F]
    {n k : ℕ} (S : RSEncoding F n k) (ι : V ↪ Fin n) (J : Finset (Fin n)) :
    (uniqueShareRSSKA S ι J).keyCard = Fintype.card F := by
  rfl

/-- Round count of `uniqueShareRSSKA` equals `1`. -/
@[simp]
theorem uniqueShareRSSKA_rounds {V F : Type u} [Fintype V] [DecidableEq V] [Field F] [Fintype F]
    {n k : ℕ} (S : RSEncoding F n k) (ι : V ↪ Fin n) (J : Finset (Fin n)) :
    (uniqueShareRSSKA S ι J).rounds = 1 := by
  rfl

private lemma uniqueShareRSSKA_uCard_none {V F : Type u} [Fintype V] [DecidableEq V] [Field F]
    [Fintype F] {n k : ℕ} (S : RSEncoding F n k) (ι : V ↪ Fin n) (J : Finset (Fin n)) :
    (uniqueShareRSSKA S ι J).uCard none = Fintype.card (F × (Fin (k - 1) → F)) := rfl

private lemma uniqueShareRSSKA_uCard_some {V F : Type u} [Fintype V] [DecidableEq V] [Field F]
    [Fintype F] {n k : ℕ} (S : RSEncoding F n k) (ι : V ↪ Fin n) (J : Finset (Fin n)) (i : V) :
    (uniqueShareRSSKA S ι J).uCard (some i) = 1 := rfl

private lemma uniqueShareRSSKA_msgCard {V F : Type u} [Fintype V] [DecidableEq V] [Field F]
    [Fintype F] {n k : ℕ} (S : RSEncoding F n k) (ι : V ↪ Fin n) (J : Finset (Fin n))
    (t : Fin (uniqueShareRSSKA S ι J).rounds) :
    (uniqueShareRSSKA S ι J).msgCard t = Fintype.card ((V → F) × (J → F)) := rfl

/-- Exact reconstruction correctness: whenever `J.card = k - 1` and `ι v ∉ J` for every `v : V`,
`uniqueShareRSSKA` has zero recovery error probability at every terminal `w : Option V`. -/
theorem uniqueShareRSSKA_recoverErrorProb {V F : Type u} [Fintype V] [DecidableEq V] [Field F]
    [Fintype F] {n k : ℕ} (S : RSEncoding F n k) (ι : V ↪ Fin n) {J : Finset (Fin n)}
    (hJ : J.card = k - 1) (hdisj : ∀ v : V, ι v ∉ J) (w : Option V) :
    (uniqueShareRSSKA S ι J).recoverErrorProb (dealerMaskSourcePMF V F) w = 0 := by
  classical
  let proto := uniqueShareRSSKA S ι J
  rw [SKAProtocol.recoverErrorProb_eq_sum]
  refine Finset.sum_eq_zero fun ⟨z, rand⟩ _ ↦ ?_
  cases w with
  | none =>
    have hkd : (uniqueShareRSSKA S ι J).keyFn z rand =
        (uniqueShareRSSKA S ι J).dec none (fun m ↦ z m none) (rand none)
          ((uniqueShareRSSKA S ι J).transcript z rand) := rfl
    simp [hkd]
  | some i =>
    by_cases hz : z 0 (some i) = z 0 none i
    · have hT : k ≤ (insert (ι i) J).card := by
        rw [Finset.card_insert_of_notMem (hdisj i), hJ]; have hk1 := S.hk1; omega
      let t0 : Fin proto.rounds := ⟨0, by rw [uniqueShareRSSKA_rounds]; decide⟩
      let sa := (Fintype.equivFin (F × (Fin (k - 1) → F))).symm
        (Fin.cast (uniqueShareRSSKA_uCard_none S ι J) (rand none))
      let msgDec := (Fintype.equivFin ((V → F) × (J → F))).symm
        (Fin.cast (uniqueShareRSSKA_msgCard S ι J t0) (proto.transcript z rand t0))
      have hmsg : msgDec = (fun v ↦ S.encode sa.1 sa.2 (ι v) + z 0 none v,
          fun j : J ↦ S.encode sa.1 sa.2 j.1) := by
        dsimp only [msgDec]; rw [SKAProtocol.transcript_apply]
        change (Fintype.equivFin _).symm (Fintype.equivFin _ _) = _
        exact Equiv.symm_apply_apply _ _
      let z0 : F := z 0 (some i)
      have hy_eq :
          (fun t : ↥(insert (ι i) J) ↦
            if ht : t.1 = ι i then msgDec.1 i - z0
            else msgDec.2 ⟨t.1, (Finset.mem_insert.mp t.2).resolve_left ht⟩) =
          fun t : ↥(insert (ι i) J) ↦ S.encode sa.1 sa.2 t.1 := by
        ext t; rw [hmsg]; dsimp only
        split_ifs with ht
        · rw [ht, show z0 = z 0 none i from hz, add_sub_cancel_right]
        · rfl
      have hdec : (uniqueShareRSSKA S ι J).dec (some i) (fun m ↦ z m (some i)) (rand (some i))
          ((uniqueShareRSSKA S ι J).transcript z rand) =
          (uniqueShareRSSKA S ι J).keyFn z rand := by
        change Fintype.equivFin F (S.decodeSecret (insert (ι i) J) fun t ↦
          if ht : t.1 = ι i then msgDec.1 i - z0
          else msgDec.2 ⟨t.1, (Finset.mem_insert.mp t.2).resolve_left ht⟩) = _
        rw [hy_eq, S.decodeSecret_encode hT sa.1 sa.2]; rfl
      simp [hdec.symm]
    · have hpmf : (uniqueShareRSSKA S ι J).samplePMF (dealerMaskSourcePMF V F) (z, rand) = 0 := by
        rw [SKAProtocol.samplePMF_apply, PMF.pi_apply, Fin.prod_univ_one,
          dealerMaskSourcePMF_apply_eq_zero_of_ne hz, zero_mul]
      simp [hpmf]

private lemma pi_finOne_eq_map {X : Type*} (P : PMF X) :
    PMF.pi (fun _ : Fin 1 ↦ P) = P.map (fun x _ ↦ x) := by
  classical
  ext z
  rw [PMF.pi_apply, Fin.prod_univ_one, PMF.map_apply, tsum_eq_single (z 0)]
  · have hz : (fun _ : Fin 1 ↦ z 0) = z := funext fun i ↦ by rw [Fin.eq_zero i]
    simp [hz]
  · intro x hx; split_ifs with h
    · exact absurd (congrFun h 0).symm hx
    · rfl

private def uniqueShareRandExpand {V F : Type u} [Fintype V] [DecidableEq V] [Field F] [Fintype F]
    {n k : ℕ} (S : RSEncoding F n k) (ι : V ↪ Fin n) (J : Finset (Fin n))
    (sa : F × (Fin (k - 1) → F)) (w : Option V) :
    Fin ((uniqueShareRSSKA S ι J).uCard w) :=
  Option.casesOn (motive := fun w ↦ Fin ((uniqueShareRSSKA S ι J).uCard w)) w
    (Fin.cast (uniqueShareRSSKA_uCard_none S ι J).symm
      (Fintype.equivFin (F × (Fin (k - 1) → F)) sa))
    (fun i ↦ Fin.cast (uniqueShareRSSKA_uCard_some S ι J i).symm (0 : Fin 1))

private lemma uniqueShareRSSKA_pi_randPMF {V F : Type u} [Fintype V] [DecidableEq V]
    [Field F] [Fintype F] {n k : ℕ} (S : RSEncoding F n k) (ι : V ↪ Fin n)
    (J : Finset (Fin n)) :
    PMF.pi (uniqueShareRSSKA S ι J).randPMF =
      ((PMF.uniformFintype F).prod (PMF.uniformFintype (Fin (k - 1) → F))).map
        (uniqueShareRandExpand S ι J) := by
  classical
  let proto := uniqueShareRSSKA S ι J
  let eSA := Fintype.equivFin (F × (Fin (k - 1) → F))
  ext u
  rw [PMF.pi_apply, Fintype.prod_option, PMF.map_apply]
  have hnone : proto.randPMF none (u none) =
      (Fintype.card (F × (Fin (k - 1) → F)) : ℝ≥0∞)⁻¹ := by
    change PMF.uniformFintype (Fin (Fintype.card (F × (Fin (k - 1) → F))))
      (Fin.cast (uniqueShareRSSKA_uCard_none S ι J) (u none)) = _
    rw [PMF.uniformFintype_apply, Fintype.card_fin]
  have hsome : (∏ i : V, proto.randPMF (some i) (u (some i))) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      change PMF.uniformFintype (Fin 1)
        (Fin.cast (uniqueShareRSSKA_uCard_some S ι J i) (u (some i))) = 1
      simp [PMF.uniformFintype_apply]
  let u0 := Fin.cast (uniqueShareRSSKA_uCard_none S ι J) (u none)
  rw [hnone, hsome, mul_one, tsum_eq_single (eSA.symm u0)]
  · have hu : u = uniqueShareRandExpand S ι J (eSA.symm u0) := funext fun w ↦ by
      cases w with
      | none => exact Fin.ext (congrArg Fin.val (eSA.apply_symm_apply u0).symm)
      | some i => exact Fin.ext (congrArg Fin.val
          (Subsingleton.elim (Fin.cast (uniqueShareRSSKA_uCard_some S ι J i) (u (some i))) 0))
    simp only [hu, ↓reduceIte, PMF.prod_apply, PMF.uniformFintype_apply, Fintype.card_prod,
      Nat.cast_mul,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  · intro sa hsa; split_ifs with h
    · exact absurd (eSA.injective (Fin.ext ((congrArg Fin.val (eSA.apply_symm_apply u0)).trans
        (congrArg Fin.val (congrFun h none))).symm)) hsa
    · rfl

/-- Zero secrecy leakage: whenever `J.card ≤ k - 1`, `uniqueShareRSSKA` achieves
`secrecyGap = 0` under the correlated uniform mask source `dealerMaskSourcePMF V F`. -/
theorem uniqueShareRSSKA_secrecyGap {V F : Type u} [Fintype V] [DecidableEq V] [Field F]
    [Fintype F] {n k : ℕ} (S : RSEncoding F n k) (ι : V ↪ Fin n) {J : Finset (Fin n)}
    (hJ : J.card ≤ k - 1) :
    (uniqueShareRSSKA S ι J).secrecyGap (dealerMaskSourcePMF V F) = 0 := by
  classical
  let proto := uniqueShareRSSKA S ι J
  have hne_key : Nonempty (Fin proto.keyCard) := Fin.pos_iff_nonempty.mp <| by
    rw [uniqueShareRSSKA_keyCard]; exact Fintype.card_pos
  have hne_tr : Nonempty (∀ t : Fin proto.rounds, Fin (proto.msgCard t)) := ⟨fun t ↦ ⟨0, by
    rw [uniqueShareRSSKA_msgCard]; exact Fintype.card_pos⟩⟩
  let eF : F ≃ Fin proto.keyCard := (Fintype.equivFin F).trans
    (finCongr (uniqueShareRSSKA_keyCard S ι J).symm)
  let eMsg := Fintype.equivFin ((V → F) × (J → F))
  let t0 : Fin proto.rounds := ⟨0, by rw [uniqueShareRSSKA_rounds]; decide⟩
  let eTr : ((V → F) × (J → F)) ≃ (∀ t : Fin proto.rounds, Fin (proto.msgCard t)) :=
    { toFun := fun m t ↦ Fin.cast (uniqueShareRSSKA_msgCard S ι J t).symm (eMsg m)
      invFun := fun tr ↦ eMsg.symm (Fin.cast (uniqueShareRSSKA_msgCard S ι J t0) (tr t0))
      left_inv := fun m ↦ by simp [Fin.cast_cast]
      right_inv := fun tr ↦ funext fun t ↦ by
        have ht : t = t0 := Fin.ext (Nat.lt_one_iff.mp
          (Nat.lt_of_lt_of_eq t.isLt (uniqueShareRSSKA_rounds S ι J)))
        subst ht; exact Fin.ext (congrArg Fin.val (eMsg.apply_symm_apply _)) }
  have hkt_eq : proto.keyTranscriptPMF (dealerMaskSourcePMF V F) =
      (PMF.uniformFintype (Fin proto.keyCard)).prod
        (PMF.uniformFintype (∀ t : Fin proto.rounds, Fin (proto.msgCard t))) := by
    rw [SKAProtocol.keyTranscriptPMF_def, SKAProtocol.samplePMF_def, PMF.map_bind,
      pi_finOne_eq_map, dealerMaskSourcePMF_def, PMF.map_comp, PMF.bind_map]
    dsimp only [Function.comp_def]
    have hinner : ∀ r : V → F,
        ((PMF.pi proto.randPMF).map fun u ↦ (fun _ : Fin 1 ↦ dealerMaskProfile r, u)).map
            (fun ω ↦ (proto.keyFn ω.1 ω.2, proto.transcript ω.1 ω.2)) =
          (((PMF.uniformFintype F).prod (PMF.uniformFintype (Fin (k - 1) → F))).map fun sa ↦
            (sa.1, (fun i ↦ S.encode sa.1 sa.2 (ι i) + r i,
              fun j : J ↦ S.encode sa.1 sa.2 j.1))).map (Prod.map eF eTr) := fun r ↦ by
      rw [PMF.map_comp, uniqueShareRSSKA_pi_randPMF, PMF.map_comp, PMF.map_comp]
      congr 1; funext ⟨s, a⟩
      dsimp only [Function.comp_def, Prod.map]
      refine Prod.ext (Fin.ext ?_) (funext fun t ↦ Fin.ext ?_)
      · dsimp only [proto, uniqueShareRSSKA, uniqueShareRandExpand]; simp; rfl
      · dsimp only; rw [SKAProtocol.transcript_apply]
        dsimp only [proto, uniqueShareRSSKA, uniqueShareRandExpand]; simp; rfl
    simp_rw [hinner]
    rw [← PMF.map_bind, pmf_bind_map_comm, pmf_prod_bind,
      bind_uniform_maskedView_eq_prod S (PMF.uniformFintype F) hJ
        (fun s a i ↦ S.encode s a (ι i)),
      pmf_prod_map, map_uniformFintype_of_bijective eF.bijective,
      map_uniformFintype_of_bijective eTr.bijective]
  rw [SKAProtocol.secrecyGap_def, hkt_eq, pmfCondEntropyReal_prod,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin proto.keyCard))).mpr rfl,
    Fintype.card_fin, sub_self]

end OperationalProtocol

/-! ### 5. Non-Vacuity Witnesses over `ZMod 5` -/

section ConcreteWitness

local instance instFactPrimeFiveRSSKA : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Concrete non-vacuity witness over `ZMod 5` with `(n, k) = (4, 2)` and `|V| = 3` terminals:
both `uniqueShareRSSKA` and Theorem 1 apply jointly on `𝔽_5` (`log 5 > 0`), with zero secrecy
gap and zero reconstruction error at all four terminals. -/
theorem exists_uniqueShareRSSKA_zmod_five :
    ∃ (S : RSEncoding (ZMod 5) 4 2) (ι : Fin 3 ↪ Fin 4) (J : Finset (Fin 4)),
      J.card = 1 ∧ (∀ v : Fin 3, ι v ∉ J) ∧ (uniqueShareRSSKA S ι J).keyCard = 5 ∧
      0 < Real.log ((uniqueShareRSSKA S ι J).keyCard : ℝ) ∧
      (uniqueShareRSSKA S ι J).secrecyGap (dealerMaskSourcePMF (Fin 3) (ZMod 5)) = 0 ∧
      (∀ u : Option (Fin 3),
        (uniqueShareRSSKA S ι J).recoverErrorProb (dealerMaskSourcePMF (Fin 3) (ZMod 5)) u = 0) ∧
      (let _ : MeasurableSpace (ZMod 5) := ⊤
       mutualInfoRV Prod.fst Prod.snd
         (maskedRSViewPMF S (PMF.uniformFintype (ZMod 5)) J).toMeasure = 0 ∧
       pmfCondEntropyReal (maskedRSViewPMF S (PMF.uniformFintype (ZMod 5)) J) = Real.log 5) := by
  obtain ⟨S⟩ := exists_rsEncoding_of_card_le (F := ZMod 5) (n := 4) (k := 2)
    (by decide) (by decide) (by rw [ZMod.card 5])
  obtain ⟨ι, J, hJ, hdisj⟩ := exists_uniqueShare_alloc (V := Fin 3) (n := 4) (k := 2) (by decide)
  have hkey : (uniqueShareRSSKA S ι J).keyCard = 5 := by rw [uniqueShareRSSKA_keyCard, ZMod.card 5]
  have hpos : 0 < Real.log ((uniqueShareRSSKA S ι J).keyCard : ℝ) := by
    rw [hkey]; exact Real.log_pos (by norm_num)
  refine ⟨S, ι, J, hJ, hdisj, hkey, hpos, uniqueShareRSSKA_secrecyGap S ι (by omega),
    fun u ↦ uniqueShareRSSKA_recoverErrorProb S ι hJ hdisj u, ?_⟩
  let _ : MeasurableSpace (ZMod 5) := ⊤
  have ht1 := theorem1_maskedRSSKA_indep_and_uniform S (PMF.uniformFintype (ZMod 5))
    (by omega : J.card ≤ 2 - 1)
  refine ⟨ht1.2.1, by simpa [ZMod.card 5] using ht1.2.2⟩

end ConcreteWitness

end Papers.arxiv_2512_18025

end
