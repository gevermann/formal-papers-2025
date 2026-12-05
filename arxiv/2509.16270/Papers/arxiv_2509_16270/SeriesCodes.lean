module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Joaquim Fernandes, "Equivalence of
   Halting Problem to Convergence of Power Series", arXiv:2509.16270 (v1),
   https://arxiv.org/abs/2509.16270. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16270.Preliminaries

/-!
# Canonical Gödel-Numbered Codes for Computable Power Series

This module defines canonical Gödel-numbered `Nat.Partrec.Code` encodings for computable real and
complex power series (matching Section 2.3 and Section 4 of `arXiv:2509.16270v1`), proves that they
characterize `(Representation.natRep, cauchyRepReal)`- and
`(Representation.natRep, cauchyRepComplex)`-computable coefficient sequences up to exact
equivalence, provides uniform s-m-n code constructors for computable rational coefficient families,
and establishes non-vacuity on genuine convergent and divergent computable power series.
-/

public section

open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2509_16270

open Computability Weihrauch PaperLib.Computability

/-- Canonical `Primcodable` natural-number encoding of a rational number `q : ℚ`. -/
abbrev ratEncode (q : ℚ) : ℕ :=
  @Encodable.encode ℚ Primcodable.toEncodable q

/-- A program `c : Nat.Partrec.Code` encodes a computable real power series coefficient sequence
`a : ℕ → ℝ` if, on input `Nat.pair n ℓ`, it halts and outputs `ratEncode q` for a rational
approximation `q : ℚ` satisfying `|a n - (q : ℝ)| ≤ 2^{-ℓ}`. -/
def IsRealSeriesCode (c : Nat.Partrec.Code) (a : ℕ → ℝ) : Prop :=
  ∀ n ℓ : ℕ, ∃ q : ℚ,
    c.eval (Nat.pair n ℓ) = Part.some (ratEncode q) ∧
    |a n - (q : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ))

/-- Definitional characterization of `IsRealSeriesCode`. -/
theorem isRealSeriesCode_iff {c : Nat.Partrec.Code} {a : ℕ → ℝ} :
    IsRealSeriesCode c a ↔
      ∀ n ℓ : ℕ, ∃ q : ℚ,
        c.eval (Nat.pair n ℓ) = Part.some (ratEncode q) ∧
        |a n - (q : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) :=
  Iff.rfl

/-- A valid real power series code uniquely determines its coefficient sequence `a : ℕ → ℝ`. -/
theorem isRealSeriesCode_unique {c : Nat.Partrec.Code} {a b : ℕ → ℝ}
    (ha : IsRealSeriesCode c a) (hb : IsRealSeriesCode c b) : a = b := by
  funext n
  by_contra hne
  have hpos : 0 < |a n - b n| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have htend : Filter.Tendsto (fun ℓ : ℕ ↦ (2 : ℝ) * ((2⁻¹ : ℝ)) ^ ℓ) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
      Filter.Tendsto (fun ℓ : ℕ ↦ ((2⁻¹ : ℝ)) ^ ℓ) Filter.atTop (𝓝 0)).const_mul (2 : ℝ)
  obtain ⟨ℓ, hℓ⟩ := (htend.eventually (gt_mem_nhds hpos)).exists
  obtain ⟨qa, hqa, hba⟩ := ha n ℓ
  obtain ⟨qb, hqb, hbb⟩ := hb n ℓ
  have hq : qa = qb := by
    have h1 : ratEncode qa = ratEncode qb := Part.some_inj.mp (hqa.symm.trans hqb)
    exact (@Encodable.encode_injective ℚ Primcodable.toEncodable) h1
  subst hq
  have htri : |a n - b n| ≤ |a n - (qa : ℝ)| + |b n - (qa : ℝ)| := by
    have h := abs_add_le (a n - (qa : ℝ)) ((qa : ℝ) - b n)
    simpa [sub_add_sub_cancel, abs_sub_comm] using h
  have hbound : |a n - b n| ≤ (2 : ℝ) * ((2⁻¹ : ℝ)) ^ ℓ := by
    have hz : (2 : ℝ) ^ (-(ℓ : ℤ)) = ((2⁻¹ : ℝ)) ^ ℓ := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    linarith [hba, hbb]
  linarith

/-- A real coefficient sequence `a : ℕ → ℝ` has a valid `IsRealSeriesCode` if and only if it is
`(Representation.natRep, cauchyRepReal)`-computable. -/
theorem exists_isRealSeriesCode_iff {a : ℕ → ℝ} :
    (∃ c : Nat.Partrec.Code, IsRealSeriesCode c a) ↔
      IsComputableMap Representation.natRep cauchyRepReal (a : ℕ →. ℝ) := by
  rw [isComputableMap_nat_cauchyRepReal_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨μ, hμ, hbnd⟩ ↦ ?_⟩
  · have htot : ∀ n : ℕ, (c.eval n).Dom := fun n ↦ by
      obtain ⟨q, hq, _⟩ := hc n.unpair.1 n.unpair.2
      rw [Nat.pair_unpair] at hq
      simp [hq]
    let g : ℕ → ℕ := fun n ↦ (c.eval n).get (htot n)
    have hg : Computable g := by
      change Partrec (g : ℕ →. ℕ)
      have hg_eq : (g : ℕ →. ℕ) = c.eval := funext fun n ↦ Part.some_get (htot n)
      rw [hg_eq]
      exact Partrec.nat_iff.mpr (Nat.Partrec.Code.exists_code.mpr ⟨c, rfl⟩)
    let μ : ℕ → ℕ → ℚ := fun n ℓ ↦ Denumerable.ofNat ℚ (g (Nat.pair n ℓ))
    have hμ : Computable₂ μ :=
      ((Computable.ofNat ℚ).comp (hg.comp Primrec₂.natPair.to_comp)).to₂
    refine ⟨μ, hμ, fun n ℓ ↦ ?_⟩
    obtain ⟨q, hq, hbq⟩ := hc n ℓ
    have hget : g (Nat.pair n ℓ) = ratEncode q :=
      Part.get_eq_of_mem (by rw [hq]; exact Part.mem_some _) _
    have hμ_eq : μ n ℓ = q := by
      dsimp only [μ]
      rw [hget]
      exact Denumerable.ofNat_encode q
    rw [hμ_eq]
    exact hbq
  · have hf : Computable (fun p : ℕ ↦ ratEncode (μ p.unpair.1 p.unpair.2)) :=
      Computable.encode.comp (hμ.comp (Computable.fst.comp Computable.unpair)
        (Computable.snd.comp Computable.unpair))
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf)
    refine ⟨c, fun n ℓ ↦ ⟨μ n ℓ, ?_, hbnd n ℓ⟩⟩
    have h := congrFun hc (Nat.pair n ℓ)
    simpa using h

/-- Every sequence encoded by an `IsRealSeriesCode` is `(natRep, cauchyRepReal)`-computable. -/
theorem IsRealSeriesCode.isComputableMap {c : Nat.Partrec.Code} {a : ℕ → ℝ}
    (h : IsRealSeriesCode c a) :
    IsComputableMap Representation.natRep cauchyRepReal (a : ℕ →. ℝ) :=
  exists_isRealSeriesCode_iff.mp ⟨c, h⟩

/-- Every coefficient of a sequence encoded by `IsRealSeriesCode` is a computable real number
(Definition 6). -/
theorem IsRealSeriesCode.isComputableReal {c : Nat.Partrec.Code} {a : ℕ → ℝ}
    (h : IsRealSeriesCode c a) (n : ℕ) : IsComputableReal (a n) :=
  isComputableReal_iff_isComputablePoint_cauchyRepReal.mpr
    (h.isComputableMap.isComputablePoint_apply (Representation.isComputablePoint_natRep n))

/-- A program `c : Nat.Partrec.Code` encodes a computable complex power series coefficient sequence
`a : ℕ → ℂ` if, on input `Nat.pair n ℓ`, it halts and outputs `Nat.pair (ratEncode qRe)
(ratEncode qIm)` for rationals `qRe, qIm : ℚ` with `‖a n - (qRe + qIm * I)‖ ≤ 2^{-ℓ}`. -/
def IsComplexSeriesCode (c : Nat.Partrec.Code) (a : ℕ → ℂ) : Prop :=
  ∀ n ℓ : ℕ, ∃ qRe qIm : ℚ,
    c.eval (Nat.pair n ℓ) = Part.some (Nat.pair (ratEncode qRe) (ratEncode qIm)) ∧
    ‖a n - ((qRe : ℂ) + (qIm : ℂ) * Complex.I)‖ ≤ (2 : ℝ) ^ (-(ℓ : ℤ))

/-- Definitional characterization of `IsComplexSeriesCode`. -/
theorem isComplexSeriesCode_iff {c : Nat.Partrec.Code} {a : ℕ → ℂ} :
    IsComplexSeriesCode c a ↔
      ∀ n ℓ : ℕ, ∃ qRe qIm : ℚ,
        c.eval (Nat.pair n ℓ) = Part.some (Nat.pair (ratEncode qRe) (ratEncode qIm)) ∧
        ‖a n - ((qRe : ℂ) + (qIm : ℂ) * Complex.I)‖ ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) :=
  Iff.rfl

/-- A valid complex power series code uniquely determines its coefficient sequence `a : ℕ → ℂ`. -/
theorem isComplexSeriesCode_unique {c : Nat.Partrec.Code} {a b : ℕ → ℂ}
    (ha : IsComplexSeriesCode c a) (hb : IsComplexSeriesCode c b) : a = b := by
  funext n
  by_contra hne
  have hpos : 0 < ‖a n - b n‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have htend : Filter.Tendsto (fun ℓ : ℕ ↦ (2 : ℝ) * ((2⁻¹ : ℝ)) ^ ℓ) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
      Filter.Tendsto (fun ℓ : ℕ ↦ ((2⁻¹ : ℝ)) ^ ℓ) Filter.atTop (𝓝 0)).const_mul (2 : ℝ)
  obtain ⟨ℓ, hℓ⟩ := (htend.eventually (gt_mem_nhds hpos)).exists
  obtain ⟨qRe1, qIm1, hq1, hb1⟩ := ha n ℓ
  obtain ⟨qRe2, qIm2, hq2, hb2⟩ := hb n ℓ
  have hpair : Nat.pair (ratEncode qRe1) (ratEncode qIm1) =
      Nat.pair (ratEncode qRe2) (ratEncode qIm2) :=
    Part.some_inj.mp (hq1.symm.trans hq2)
  have hRe : qRe1 = qRe2 := (@Encodable.encode_injective ℚ Primcodable.toEncodable)
    (Nat.pair_eq_pair.mp hpair).1
  have hIm : qIm1 = qIm2 := (@Encodable.encode_injective ℚ Primcodable.toEncodable)
    (Nat.pair_eq_pair.mp hpair).2
  subst hRe hIm
  let w : ℂ := (qRe1 : ℂ) + (qIm1 : ℂ) * Complex.I
  have htri : ‖a n - b n‖ ≤ ‖a n - w‖ + ‖b n - w‖ := by
    have h := norm_add_le (a n - w) (w - b n)
    simpa [sub_add_sub_cancel, norm_sub_rev] using h
  have hbound : ‖a n - b n‖ ≤ (2 : ℝ) * ((2⁻¹ : ℝ)) ^ ℓ := by
    have hz : (2 : ℝ) ^ (-(ℓ : ℤ)) = ((2⁻¹ : ℝ)) ^ ℓ := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    linarith [hb1, hb2]
  linarith

/-- A complex coefficient sequence `a : ℕ → ℂ` has a valid `IsComplexSeriesCode` if and only if it
is `(Representation.natRep, cauchyRepComplex)`-computable. -/
theorem exists_isComplexSeriesCode_iff {a : ℕ → ℂ} :
    (∃ c : Nat.Partrec.Code, IsComplexSeriesCode c a) ↔
      IsComputableMap Representation.natRep cauchyRepComplex (a : ℕ →. ℂ) := by
  rw [isComputableMap_nat_cauchyRepComplex_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨μRe, μIm, hμRe, hμIm, hbnd⟩ ↦ ?_⟩
  · have htot : ∀ n : ℕ, (c.eval n).Dom := fun n ↦ by
      obtain ⟨qRe, qIm, hq, _⟩ := hc n.unpair.1 n.unpair.2
      rw [Nat.pair_unpair] at hq
      simp [hq]
    let g : ℕ → ℕ := fun n ↦ (c.eval n).get (htot n)
    have hg : Computable g := by
      change Partrec (g : ℕ →. ℕ)
      have hg_eq : (g : ℕ →. ℕ) = c.eval := funext fun n ↦ Part.some_get (htot n)
      rw [hg_eq]
      exact Partrec.nat_iff.mpr (Nat.Partrec.Code.exists_code.mpr ⟨c, rfl⟩)
    let μRe : ℕ → ℕ → ℚ := fun n ℓ ↦ Denumerable.ofNat ℚ (g (Nat.pair n ℓ)).unpair.1
    let μIm : ℕ → ℕ → ℚ := fun n ℓ ↦ Denumerable.ofNat ℚ (g (Nat.pair n ℓ)).unpair.2
    have hμRe : Computable₂ μRe :=
      ((Computable.ofNat ℚ).comp
        (Computable.fst.comp (Computable.unpair.comp (hg.comp Primrec₂.natPair.to_comp)))).to₂
    have hμIm : Computable₂ μIm :=
      ((Computable.ofNat ℚ).comp
        (Computable.snd.comp (Computable.unpair.comp (hg.comp Primrec₂.natPair.to_comp)))).to₂
    refine ⟨μRe, μIm, hμRe, hμIm, fun n ℓ ↦ ?_⟩
    obtain ⟨qRe, qIm, hq, hbq⟩ := hc n ℓ
    have hget : g (Nat.pair n ℓ) = Nat.pair (ratEncode qRe) (ratEncode qIm) :=
      Part.get_eq_of_mem (by rw [hq]; exact Part.mem_some _) _
    have h1 : μRe n ℓ = qRe := by
      dsimp only [μRe]
      rw [hget, Nat.unpair_pair]
      exact Denumerable.ofNat_encode qRe
    have h2 : μIm n ℓ = qIm := by
      dsimp only [μIm]
      rw [hget, Nat.unpair_pair]
      exact Denumerable.ofNat_encode qIm
    rw [h1, h2]
    exact hbq
  · have hf : Computable (fun p : ℕ ↦
        Nat.pair (ratEncode (μRe p.unpair.1 p.unpair.2))
          (ratEncode (μIm p.unpair.1 p.unpair.2))) :=
      Primrec₂.natPair.to_comp.comp
        (Computable.encode.comp (hμRe.comp (Computable.fst.comp Computable.unpair)
          (Computable.snd.comp Computable.unpair)))
        (Computable.encode.comp (hμIm.comp (Computable.fst.comp Computable.unpair)
          (Computable.snd.comp Computable.unpair)))
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf)
    refine ⟨c, fun n ℓ ↦ ⟨μRe n ℓ, μIm n ℓ, ?_, hbnd n ℓ⟩⟩
    have h := congrFun hc (Nat.pair n ℓ)
    simpa using h

/-- Every sequence encoded by an `IsComplexSeriesCode` is `(natRep, cauchyRepComplex)`-computable.
-/
theorem IsComplexSeriesCode.isComputableMap {c : Nat.Partrec.Code} {a : ℕ → ℂ}
    (h : IsComplexSeriesCode c a) :
    IsComputableMap Representation.natRep cauchyRepComplex (a : ℕ →. ℂ) :=
  exists_isComplexSeriesCode_iff.mp ⟨c, h⟩

/-- Uniform s-m-n builder: given a computable family `f : α → ℕ → ℚ`, produces a computable map
`code : α → Nat.Partrec.Code` whose outputs are valid `IsRealSeriesCode`s for `n ↦ (f x n : ℝ)`. -/
theorem exists_computable_realSeriesCode_of_rat {α : Type*} [Primcodable α]
    {f : α → ℕ → ℚ} (hf : Computable₂ f) :
    ∃ code : α → Nat.Partrec.Code, Computable code ∧
      ∀ x : α, IsRealSeriesCode (code x) (fun n : ℕ ↦ (f x n : ℝ)) := by
  have hdec : Computable (fun p : ℕ ↦ Encodable.decode (α := α) p.unpair.1) :=
    Computable.decode.comp (Computable.fst.comp Computable.unpair)
  have hbranch : Computable₂ (fun p : ℕ ↦ fun x : α ↦ ratEncode (f x p.unpair.2.unpair.1)) :=
    (Computable.encode.comp (hf.comp Computable.snd
      (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp
        (Computable.unpair.comp Computable.fst)))))).to₂
  have hraw := Computable.option_casesOn hdec (Computable.const 0) hbranch
  obtain ⟨u, hu⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hraw)
  refine ⟨fun x ↦ Nat.Partrec.Code.curry u (Encodable.encode x),
    Nat.Partrec.Code.primrec₂_curry.to_comp.comp (Computable.const u) Computable.encode,
    fun x n ℓ ↦ ⟨f x n, ?_, by rw [sub_self, abs_zero]; positivity⟩⟩
  rw [Nat.Partrec.Code.eval_curry]
  have h := congrFun hu (Nat.pair (Encodable.encode x) (Nat.pair n ℓ))
  simpa [Encodable.encodek] using h

/-- Uniform s-m-n builder for complex series: given a computable family `f : α → ℕ → ℚ`, produces a
computable map `code : α → Nat.Partrec.Code` whose outputs are valid `IsComplexSeriesCode`s for
`n ↦ (f x n : ℂ)`. -/
theorem exists_computable_complexSeriesCode_of_rat {α : Type*} [Primcodable α]
    {f : α → ℕ → ℚ} (hf : Computable₂ f) :
    ∃ code : α → Nat.Partrec.Code, Computable code ∧
      ∀ x : α, IsComplexSeriesCode (code x) (fun n : ℕ ↦ (f x n : ℂ)) := by
  have hdec : Computable (fun p : ℕ ↦ Encodable.decode (α := α) p.unpair.1) :=
    Computable.decode.comp (Computable.fst.comp Computable.unpair)
  have hbranch : Computable₂ (fun p : ℕ ↦ fun x : α ↦
      Nat.pair (ratEncode (f x p.unpair.2.unpair.1)) (ratEncode (0 : ℚ))) :=
    (Primrec₂.natPair.to_comp.comp
      (Computable.encode.comp (hf.comp Computable.snd
        (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp
          (Computable.unpair.comp Computable.fst))))))
      (Computable.const (ratEncode (0 : ℚ)))).to₂
  have hraw := Computable.option_casesOn hdec (Computable.const 0) hbranch
  obtain ⟨u, hu⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hraw)
  refine ⟨fun x ↦ Nat.Partrec.Code.curry u (Encodable.encode x),
    Nat.Partrec.Code.primrec₂_curry.to_comp.comp (Computable.const u) Computable.encode,
    fun x n ℓ ↦ ⟨f x n, 0, ?_, by simp⟩⟩
  rw [Nat.Partrec.Code.eval_curry]
  have h := congrFun hu (Nat.pair (Encodable.encode x) (Nat.pair n ℓ))
  simpa [Encodable.encodek] using h

/-- Non-vacuity witness for computable real and complex power series codes: the constant-zero
series and the constant-one geometric series both admit valid `IsRealSeriesCode` and
`IsComplexSeriesCode` codes. -/
theorem nonvacuity_computable_series_codes :
    (∃ c₀ : Nat.Partrec.Code, IsRealSeriesCode c₀ (fun _ : ℕ ↦ (0 : ℝ))) ∧
    (∃ c₁ : Nat.Partrec.Code, IsRealSeriesCode c₁ (fun _ : ℕ ↦ (1 : ℝ))) ∧
    (∃ d₀ : Nat.Partrec.Code, IsComplexSeriesCode d₀ (fun _ : ℕ ↦ (0 : ℂ))) ∧
    (∃ d₁ : Nat.Partrec.Code, IsComplexSeriesCode d₁ (fun _ : ℕ ↦ (1 : ℂ))) := by
  obtain ⟨r0, _, hr0⟩ := exists_computable_realSeriesCode_of_rat
    (α := Unit) (f := fun _ _ ↦ (0 : ℚ)) (Computable.const (0 : ℚ)).to₂
  obtain ⟨r1, _, hr1⟩ := exists_computable_realSeriesCode_of_rat
    (α := Unit) (f := fun _ _ ↦ (1 : ℚ)) (Computable.const (1 : ℚ)).to₂
  obtain ⟨c0, _, hc0⟩ := exists_computable_complexSeriesCode_of_rat
    (α := Unit) (f := fun _ _ ↦ (0 : ℚ)) (Computable.const (0 : ℚ)).to₂
  obtain ⟨c1, _, hc1⟩ := exists_computable_complexSeriesCode_of_rat
    (α := Unit) (f := fun _ _ ↦ (1 : ℚ)) (Computable.const (1 : ℚ)).to₂
  exact ⟨⟨r0 (), by simpa using hr0 ()⟩, ⟨r1 (), by simpa using hr1 ()⟩,
    ⟨c0 (), by simpa using hc0 ()⟩, ⟨c1 (), by simpa using hc1 ()⟩⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Section 2.3 (Definition 9, Theorem 2,
and Algorithm 1), instantiated on the geometric series `a n = 1` with radius `R = 1`, modulus
`M k = 1`, and evaluation point `z₀ = 1 / 2`. -/
theorem nonvacuity_section2_theorem2_and_algorithm1 :
    let a : ℕ → ℂ := fun _ ↦ 1
    let R : ℝ := 1
    let M : ℕ → ℕ := fun _ ↦ 1
    let z₀ : ℂ := (1 / 2 : ℂ)
    IsComputableMap Representation.natRep cauchyRepComplex (a : ℕ →. ℂ) ∧
    0 < R ∧ cauchyRepReal.IsComputablePoint R ∧ Computable M ∧
    (∀ k n : ℕ, M k ≤ n → 1 ≤ n →
      ‖a n‖ ^ (1 / (n : ℝ)) < 1 / R + (2 : ℝ) ^ (-(k : ℤ))) ∧
    IsEffectivelyComputablePowerSeriesOn a (Metric.ball (0 : ℂ) R) ∧
    (∃ N : ℕ → ℝ → ℕ, HasDiskConvergenceRate a (Metric.ball (0 : ℂ) R) N ∧
      z₀ ∈ Metric.ball (0 : ℂ) R ∧
      ∀ m : ℕ, ‖effectivePartialSum z₀ m a N - powerSeriesSum a z₀‖ < (2 : ℝ) ^ (-(m : ℤ))) ∧
    (∃ Nrat : ℕ × ℚ →. ℕ, HasComputableRatDiskConvergenceRate a (Metric.ball (0 : ℂ) R) Nrat) := by
  dsimp only
  obtain ⟨c, _, hc⟩ := exists_computable_complexSeriesCode_of_rat
    (α := Unit) (f := fun _ _ ↦ (1 : ℚ)) (Computable.const (1 : ℚ)).to₂
  have ha : IsComputableMap Representation.natRep cauchyRepComplex
      (((fun _ : ℕ ↦ (1 : ℂ)) : ℕ → ℂ) : ℕ →. ℂ) :=
    (by simpa using hc () : IsComplexSeriesCode (c ()) (fun _ : ℕ ↦ (1 : ℂ))).isComputableMap
  have hR : (0 : ℝ) < 1 := zero_lt_one
  have hR_comp : cauchyRepReal.IsComputablePoint (1 : ℝ) := by
    simpa using isComputablePoint_cauchyRepReal_rat 1
  have hM_comp : Computable (fun _ : ℕ ↦ (1 : ℕ)) := Computable.const 1
  have hM : ∀ k n : ℕ, (1 : ℕ) ≤ n → 1 ≤ n →
      ‖(1 : ℂ)‖ ^ (1 / (n : ℝ)) < 1 / (1 : ℝ) + (2 : ℝ) ^ (-(k : ℤ)) := by
    intro k n _ _
    simp only [norm_one, Real.one_rpow, div_one]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
    linarith
  obtain ⟨N, hN⟩ := theorem2_hasDiskConvergenceRate hM
  have hz₀ : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) (1 : ℝ) := by
    simp [Metric.mem_ball]
    norm_num
  exact ⟨ha, hR, hR_comp, hM_comp, hM,
    (theorem2_effective_convergence_criterion ha hR hM).1,
    ⟨N, hN, hz₀, fun m ↦ norm_effectivePartialSum_sub_powerSeriesSum_lt hN hz₀ m⟩,
    theorem2_exists_computable_rat_convergence_rate hR hR_comp hM_comp hM⟩

end Papers.arxiv_2509_16270

end
