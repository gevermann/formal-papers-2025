module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, Alexander Holroyd, Sangchul
   Lee, David Sivakoff, "Polluted Modified Bootstrap Percolation", arXiv:2503.15746,
   https://arxiv.org/abs/2503.15746, DOI: https://doi.org/10.1214/25-ecp713. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15746.Measure

/-!
# Polluted Modified Bootstrap Percolation: Good-Box Measurability and Probability Bounds

This module establishes the locality, block-$\sigma$-algebra measurability, pairwise lattice
disjointness, and translation invariance of the Section 3 good-box events (`IsGoodSquare`,
`IsGoodBox`), defines the logarithmic scale $n(p) = \lfloor \log \log p^{-1} \rfloor$
(`goodParamN`), and proves that $\mathbb{P}_{p,q}(B_z \text{ is good}) \to 1$ as $p \to 0^+$
whenever $q \le p^2 / (\log(1/p) \cdot n(p)^4)$ under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2503_15746

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Locality, block-$\sigma$-algebra measurability, disjointness, and translation invariance -/

private lemma isGoodSquare_of_congr {n p : ℝ} {x₀ y₀ : ℤ} {ξ₁ ξ₂ : (ℤ × ℤ) → SiteState}
    (h : ∀ u ∈ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p), ξ₁ u = ξ₂ u)
    (hg : IsGoodSquare n p x₀ y₀ ξ₁) : IsGoodSquare n p x₀ y₀ ξ₂ where
  g1 u hu v hv huv hcu hcv :=
    hg.g1 u hu v hv huv ((h u hu).trans hcu) ((h v hv).trans hcv)
  g2 x hx hcx := by
    obtain ⟨⟨dE, hdE, hmE, hoE⟩, ⟨dW, hdW, hmW, hoW⟩,
      ⟨dN, hdN, hmN, hoN⟩, ⟨dS, hdS, hmS, hoS⟩⟩ := hg.g2 x hx ((h x hx).trans hcx)
    exact ⟨⟨dE, hdE, hmE, (h _ hmE).symm.trans hoE⟩,
      ⟨dW, hdW, hmW, (h _ hmW).symm.trans hoW⟩,
      ⟨dN, hdN, hmN, (h _ hmN).symm.trans hoN⟩,
      ⟨dS, hdS, hmS, (h _ hmS).symm.trans hoS⟩⟩
  g3 hL := by
    obtain ⟨hH, hV⟩ := hg.g3 hL
    refine ⟨fun x y hsub ↦ ?_, fun x y hsub ↦ ?_⟩
    · obtain ⟨u, hu, hou⟩ := hH x y hsub
      exact ⟨u, hu, (h u (hsub hu)).symm.trans hou⟩
    · obtain ⟨u, hu, hou⟩ := hV x y hsub
      exact ⟨u, hu, (h u (hsub hu)).symm.trans hou⟩
  g4 hN hH₁ := by
    obtain ⟨hH, hV⟩ := hg.g4 hN hH₁
    refine ⟨fun x y hsub ↦ ?_, fun x y hsub ↦ ?_⟩
    · have heq : (rectFinset x y (goodBoxSide n p) (goodStripHeight n p)).filter
          (fun u ↦ ξ₂ u = .closed) =
          (rectFinset x y (goodBoxSide n p) (goodStripHeight n p)).filter
          (fun u ↦ ξ₁ u = .closed) :=
        Finset.filter_congr fun u hu ↦ by rw [h u (hsub hu)]
      rw [heq]; exact hH x y hsub
    · have heq : (rectFinset x y (goodStripHeight n p) (goodBoxSide n p)).filter
          (fun u ↦ ξ₂ u = .closed) =
          (rectFinset x y (goodStripHeight n p) (goodBoxSide n p)).filter
          (fun u ↦ ξ₁ u = .closed) :=
        Finset.filter_congr fun u hu ↦ by rw [h u (hsub hu)]
      rw [heq]; exact hV x y hsub
  g5 x hx hcx := hg.g5 x hx ((h x hx).trans hcx)
  g6 u hu v hv hcu hcv hrc :=
    hg.g6 u hu v hv ((h u hu).trans hcu) ((h v hv).trans hcv) hrc

/-- `IsGoodSquare n p x₀ y₀ ξ` depends only on the restriction of $\xi$ to the finite square
`rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p)`. -/
lemma isGoodSquare_congr {n p : ℝ} {x₀ y₀ : ℤ} {ξ₁ ξ₂ : (ℤ × ℤ) → SiteState}
    (h : ∀ u ∈ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p), ξ₁ u = ξ₂ u) :
    IsGoodSquare n p x₀ y₀ ξ₁ ↔ IsGoodSquare n p x₀ y₀ ξ₂ :=
  ⟨isGoodSquare_of_congr h, isGoodSquare_of_congr fun u hu ↦ (h u hu).symm⟩

/-- `IsGoodBox n p z ξ` depends only on the restriction of $\xi$ to `goodBox n p z`. -/
lemma isGoodBox_congr {n p : ℝ} {z : ℤ × ℤ} {ξ₁ ξ₂ : (ℤ × ℤ) → SiteState}
    (h : ∀ u ∈ goodBox n p z, ξ₁ u = ξ₂ u) :
    IsGoodBox n p z ξ₁ ↔ IsGoodBox n p z ξ₂ := by
  rw [isGoodBox_iff, isGoodBox_iff]
  exact isGoodSquare_congr fun u hu ↦ h u (by rw [goodBox_def]; exact hu)

/-- Classical decidability of `IsGoodSquare` within the paper namespace. -/
noncomputable scoped instance instDecidableIsGoodSquare (n p : ℝ) (x₀ y₀ : ℤ)
    (ξ : (ℤ × ℤ) → SiteState) : Decidable (IsGoodSquare n p x₀ y₀ ξ) :=
  Classical.propDecidable _

/-- Classical decidability of `IsGoodBox` within the paper namespace. -/
noncomputable scoped instance instDecidableIsGoodBox (n p : ℝ) (z : ℤ × ℤ)
    (ξ : (ℤ × ℤ) → SiteState) : Decidable (IsGoodBox n p z ξ) :=
  Classical.propDecidable _

/-- `decide (IsGoodSquare n p x₀ y₀ ·)` is measurable with respect to the coordinate block
`rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p)`. -/
lemma measurable_blockSigma_decide_isGoodSquare (n p : ℝ) (x₀ y₀ : ℤ)
    [DecidablePred (IsGoodSquare n p x₀ y₀)] :
    Measurable[TauCeti.Probability.blockSigma (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i)
      (rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p) : Set (ℤ × ℤ))]
      (fun ξ ↦ decide (IsGoodSquare n p x₀ y₀ ξ)) := by
  let B := rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p)
  let res : ((ℤ × ℤ) → SiteState) → (B → SiteState) := fun ξ y ↦ ξ y.1
  let extCfg : (B → SiteState) → ((ℤ × ℤ) → SiteState) :=
    fun σ y ↦ if hy : y ∈ B then σ ⟨y, hy⟩ else .openSite
  have hres : Measurable[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (B : Set (ℤ × ℤ))] res :=
    @Measurable.of_eval _ _ _
      (TauCeti.Probability.blockSigma (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (B : Set (ℤ × ℤ)))
      _ res fun (y : B) ↦
        TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) y.2
  have heq : (fun ξ ↦ decide (IsGoodSquare n p x₀ y₀ ξ)) =
      (fun σ ↦ decide (IsGoodSquare n p x₀ y₀ (extCfg σ))) ∘ res := by
    ext ξ
    simp only [Function.comp_apply, decide_eq_decide]
    exact isGoodSquare_congr fun u hu ↦ by
      have huB : u ∈ B := hu
      simp [res, extCfg, huB]
  rw [heq]
  exact (measurable_of_countable _).comp hres

/-- `decide (IsGoodBox n p z ·)` is measurable with respect to the coordinate block
`goodBox n p z`. -/
lemma measurable_blockSigma_decide_isGoodBox (n p : ℝ) (z : ℤ × ℤ)
    [DecidablePred (IsGoodBox n p z)] :
    Measurable[TauCeti.Probability.blockSigma (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i)
      (goodBox n p z : Set (ℤ × ℤ))]
      (fun ξ ↦ decide (IsGoodBox n p z ξ)) := by
  have heq : (fun ξ ↦ decide (IsGoodBox n p z ξ)) =
      fun ξ ↦ decide (IsGoodSquare n p ((goodBoxSide n p : ℤ) * z.1)
        ((goodBoxSide n p : ℤ) * z.2) ξ) := by
    ext ξ; simp [isGoodBox_iff]
  rw [heq, goodBox_def]
  exact measurable_blockSigma_decide_isGoodSquare n p _ _

/-- The good-square event is measurable with respect to the coordinate block
`rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p)`. -/
lemma measurableSet_blockSigma_isGoodSquare (n p : ℝ) (x₀ y₀ : ℤ) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i)
      (rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p) : Set (ℤ × ℤ))]
      {ξ | IsGoodSquare n p x₀ y₀ ξ} := by
  have heq : {ξ : (ℤ × ℤ) → SiteState | IsGoodSquare n p x₀ y₀ ξ} =
      (fun ξ ↦ decide (IsGoodSquare n p x₀ y₀ ξ)) ⁻¹' {true} := by
    ext ξ; simp
  rw [heq]
  exact (measurableSet_singleton true).preimage
    (measurable_blockSigma_decide_isGoodSquare n p x₀ y₀)

/-- The good-box event `{ξ | IsGoodBox n p z ξ}` is measurable with respect to the coordinate
block `goodBox n p z`. -/
lemma measurableSet_blockSigma_isGoodBox (n p : ℝ) (z : ℤ × ℤ) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i)
      (goodBox n p z : Set (ℤ × ℤ))]
      {ξ | IsGoodBox n p z ξ} := by
  have heq : {ξ : (ℤ × ℤ) → SiteState | IsGoodBox n p z ξ} =
      (fun ξ ↦ decide (IsGoodBox n p z ξ)) ⁻¹' {true} := by
    ext ξ; simp
  rw [heq]
  exact (measurableSet_singleton true).preimage (measurable_blockSigma_decide_isGoodBox n p z)

lemma measurableSet_isGoodSquare (n p : ℝ) (x₀ y₀ : ℤ) :
    MeasurableSet {ξ : (ℤ × ℤ) → SiteState | IsGoodSquare n p x₀ y₀ ξ} :=
  TauCeti.Probability.blockSigma_le _ (fun i _ ↦ measurable_pi_apply i) _
    (measurableSet_blockSigma_isGoodSquare n p x₀ y₀)

lemma measurableSet_isGoodBox (n p : ℝ) (z : ℤ × ℤ) :
    MeasurableSet {ξ : (ℤ × ℤ) → SiteState | IsGoodBox n p z ξ} :=
  TauCeti.Probability.blockSigma_le _ (fun i _ ↦ measurable_pi_apply i) _
    (measurableSet_blockSigma_isGoodBox n p z)

/-- Distinct lattice indices $z \ne w$ yield disjoint finite boxes `goodBox n p z` and
`goodBox n p w` whenever `1 ≤ goodBoxSide n p` (and in fact unconditionally, since `goodBoxSide = 0`
gives empty boxes). -/
lemma goodBox_finset_disjoint {n p : ℝ} (_hN : 1 ≤ goodBoxSide n p) {z w : ℤ × ℤ}
    (hzw : z ≠ w) : Disjoint (goodBox n p z) (goodBox n p w) := by
  rw [Finset.disjoint_left]
  intro u huz huw
  rw [goodBox_def, mem_rectFinset_iff] at huz huw
  set N : ℤ := (goodBoxSide n p : ℤ)
  have h1 : z.1 = w.1 := by
    rcases lt_trichotomy z.1 w.1 with hlt | heq | hgt
    · have : N * (z.1 + 1) ≤ N * w.1 := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      linarith [huz.1.2, huw.1.1]
    · exact heq
    · have : N * (w.1 + 1) ≤ N * z.1 := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      linarith [huw.1.2, huz.1.1]
  have h2 : z.2 = w.2 := by
    rcases lt_trichotomy z.2 w.2 with hlt | heq | hgt
    · have : N * (z.2 + 1) ≤ N * w.2 := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      linarith [huz.2.2, huw.2.1]
    · exact heq
    · have : N * (w.2 + 1) ≤ N * z.2 := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      linarith [huw.2.2, huz.2.1]
  exact hzw (Prod.ext h1 h2)

/-- Pairwise disjointness of the carrier sets `(goodBox n p z : Set (ℤ × ℤ))` for $z \ne w$. -/
lemma goodBox_disjoint {n p : ℝ} (hN : 1 ≤ goodBoxSide n p) {z w : ℤ × ℤ} (hzw : z ≠ w) :
    Disjoint (goodBox n p z : Set (ℤ × ℤ)) (goodBox n p w : Set (ℤ × ℤ)) :=
  Finset.disjoint_coe.mpr (goodBox_finset_disjoint hN hzw)

/-- Translation invariance of the infinite product measure `pollutedMeasure p q` on $\mathbb{Z}^2$.
-/
lemma pollutedMeasure_map_translate (p q : ℝ) (v : ℤ × ℤ) :
    (pollutedMeasure p q).map (fun ξ x ↦ ξ (x + v)) = pollutedMeasure p q := by
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := Equiv.addRight (-v)
  have hfun : (fun (ξ : (ℤ × ℤ) → SiteState) x ↦ ξ (x + v)) =
      MeasurableEquiv.piCongrLeft (fun _ : ℤ × ℤ ↦ SiteState) e := by
    ext ξ x
    rw [MeasurableEquiv.coe_piCongrLeft]
    have hx : x = e (x + v) := by simp [e]
    conv_rhs => rw [hx]
    exact (Equiv.piCongrLeft_apply_apply (fun _ : ℤ × ℤ ↦ SiteState) e ξ (x + v)).symm
  rw [hfun, pollutedMeasure_def]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : ℤ × ℤ ↦ pollutedSiteMeasure p q) e

private lemma rectFinset_map_add (x y : ℤ) (W H : ℕ) (v : ℤ × ℤ) :
    (rectFinset x y W H).map ⟨fun u ↦ u + v, add_left_injective v⟩ =
      rectFinset (x + v.1) (y + v.2) W H := by
  ext u
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_rectFinset_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simp only [Prod.fst_add, Prod.snd_add]; omega
  · intro hu
    refine ⟨u - v, ?_, sub_add_cancel u v⟩
    simp only [Prod.fst_sub, Prod.snd_sub]; omega

private lemma isGoodSquare_add_shift {n p : ℝ} {x₀ y₀ : ℤ} {v : ℤ × ℤ}
    {ξ : (ℤ × ℤ) → SiteState} (hg : IsGoodSquare n p (x₀ + v.1) (y₀ + v.2) ξ) :
    IsGoodSquare n p x₀ y₀ (fun u ↦ ξ (u + v)) := by
  have hmem {x y : ℤ} {W H : ℕ} {u : ℤ × ℤ} :
      u ∈ rectFinset x y W H ↔ u + v ∈ rectFinset (x + v.1) (y + v.2) W H := by
    simp only [mem_rectFinset_iff, Prod.fst_add, Prod.snd_add]; omega
  have hsub_shift {x y : ℤ} {W H : ℕ}
      (hs : rectFinset x y W H ⊆ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p)) :
      rectFinset (x + v.1) (y + v.2) W H ⊆
        rectFinset (x₀ + v.1) (y₀ + v.2) (goodBoxSide n p) (goodBoxSide n p) := by
    rw [← rectFinset_map_add x y W H v, ← rectFinset_map_add x₀ y₀ _ _ v]
    exact Finset.map_subset_map.mpr hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu w hw huw hcu hcw
    have hd : lInfDistZ2 (u + v) (w + v) = lInfDistZ2 u w := by
      simp [lInfDistZ2_def]
    rw [← hd]
    exact hg.g1 (u + v) (hmem.mp hu) (w + v) (hmem.mp hw)
      (fun h ↦ huw (add_right_cancel h)) hcu hcw
  · intro x hx hcx
    obtain ⟨⟨dE, hdE, hmE, hoE⟩, ⟨dW, hdW, hmW, hoW⟩,
      ⟨dN, hdN, hmN, hoN⟩, ⟨dS, hdS, hmS, hoS⟩⟩ := hg.g2 (x + v) (hmem.mp hx) hcx
    have pE : (x.1 + (dE : ℤ), x.2) + v = ((x + v).1 + (dE : ℤ), (x + v).2) :=
      Prod.ext (by simp; omega) (by simp)
    have pW : (x.1 - (dW : ℤ), x.2) + v = ((x + v).1 - (dW : ℤ), (x + v).2) :=
      Prod.ext (by simp; omega) (by simp)
    have pN : (x.1, x.2 + (dN : ℤ)) + v = ((x + v).1, (x + v).2 + (dN : ℤ)) :=
      Prod.ext (by simp) (by simp; omega)
    have pS : (x.1, x.2 - (dS : ℤ)) + v = ((x + v).1, (x + v).2 - (dS : ℤ)) :=
      Prod.ext (by simp) (by simp; omega)
    exact ⟨⟨dE, hdE, hmem.mpr (pE.symm ▸ hmE), pE.symm ▸ hoE⟩,
      ⟨dW, hdW, hmem.mpr (pW.symm ▸ hmW), pW.symm ▸ hoW⟩,
      ⟨dN, hdN, hmem.mpr (pN.symm ▸ hmN), pN.symm ▸ hoN⟩,
      ⟨dS, hdS, hmem.mpr (pS.symm ▸ hmS), pS.symm ▸ hoS⟩⟩
  · intro hL
    obtain ⟨hH, hV⟩ := hg.g3 hL
    refine ⟨fun x y hs ↦ ?_, fun x y hs ↦ ?_⟩
    · obtain ⟨u, hu, hou⟩ := hH (x + v.1) (y + v.2) (hsub_shift hs)
      exact ⟨u - v, hmem.mpr (by simpa using hu), by simpa using hou⟩
    · obtain ⟨u, hu, hou⟩ := hV (x + v.1) (y + v.2) (hsub_shift hs)
      exact ⟨u - v, hmem.mpr (by simpa using hu), by simpa using hou⟩
  · intro hN hH₁
    obtain ⟨hH, hV⟩ := hg.g4 hN hH₁
    refine ⟨fun x y hs ↦ ?_, fun x y hs ↦ ?_⟩
    · have hcard := hH (x + v.1) (y + v.2) (hsub_shift hs)
      rw [← rectFinset_map_add x y _ _ v, Finset.filter_map, Finset.card_map] at hcard
      exact hcard
    · have hcard := hV (x + v.1) (y + v.2) (hsub_shift hs)
      rw [← rectFinset_map_add x y _ _ v, Finset.filter_map, Finset.card_map] at hcard
      exact hcard
  · intro x hx hcx
    have h5 := hg.g5 (x + v) (hmem.mp hx) hcx
    simp only [Prod.fst_add, Prod.snd_add] at h5
    omega
  · intro u hu w hw hcu hcw hrc
    have hrc' : (u + v).1 = (w + v).1 ∨ (u + v).2 = (w + v).2 :=
      hrc.imp (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
    exact add_right_cancel (hg.g6 (u + v) (hmem.mp hu) (w + v) (hmem.mp hw) hcu hcw hrc')

/-- Shifting a good square by $(x_0, y_0)$ corresponds to shifting the configuration by
$(x_0, y_0)$. -/
lemma isGoodSquare_translate_iff (n p : ℝ) (x₀ y₀ : ℤ) (ξ : (ℤ × ℤ) → SiteState) :
    IsGoodSquare n p x₀ y₀ ξ ↔ IsGoodSquare n p 0 0 (fun u ↦ ξ (u + (x₀, y₀))) := by
  constructor
  · intro hg
    exact isGoodSquare_add_shift (x₀ := 0) (y₀ := 0) (v := (x₀, y₀)) (by simpa using hg)
  · intro hg
    have hg' := isGoodSquare_add_shift (x₀ := x₀) (y₀ := y₀) (v := (-x₀, -y₀))
      (ξ := fun u ↦ ξ (u + (x₀, y₀))) (by simpa using hg)
    exact isGoodSquare_of_congr (fun u _ ↦ by
      have : u + (-x₀, -y₀) + (x₀, y₀) = u := Prod.ext (by simp) (by simp)
      rw [this]) hg'

/-- Translation invariance of the probability of `IsGoodSquare`. -/
lemma pollutedMeasure_real_isGoodSquare (n p q : ℝ) (x₀ y₀ : ℤ) :
    (pollutedMeasure p q).real {ξ | IsGoodSquare n p x₀ y₀ ξ} =
      (pollutedMeasure p q).real {ξ | IsGoodSquare n p 0 0 ξ} := by
  have hmeas_tr : Measurable fun (ξ : (ℤ × ℤ) → SiteState) u ↦ ξ (u + (x₀, y₀)) :=
    Measurable.of_eval fun u ↦ measurable_pi_apply (u + (x₀, y₀))
  have hset : {ξ : (ℤ × ℤ) → SiteState | IsGoodSquare n p x₀ y₀ ξ} =
      (fun ξ u ↦ ξ (u + (x₀, y₀))) ⁻¹' {ξ | IsGoodSquare n p 0 0 ξ} := by
    ext ξ; exact isGoodSquare_translate_iff n p x₀ y₀ ξ
  rw [hset, ← map_measureReal_apply hmeas_tr (measurableSet_isGoodSquare n p 0 0),
    pollutedMeasure_map_translate]

/-- Translation invariance of the probability of `IsGoodBox` across $z \in \mathbb{Z}^2$. -/
lemma pollutedMeasure_real_isGoodBox (n p q : ℝ) (z : ℤ × ℤ) :
    (pollutedMeasure p q).real {ξ | IsGoodBox n p z ξ} =
      (pollutedMeasure p q).real {ξ | IsGoodBox n p (0, 0) ξ} := by
  simp only [isGoodBox_iff, mul_zero]
  exact pollutedMeasure_real_isGoodSquare n p q _ _

/-- Translation invariance of the failure probability of `IsGoodBox` across $z \in \mathbb{Z}^2$. -/
lemma pollutedMeasure_real_not_isGoodBox (n p q : ℝ) (z : ℤ × ℤ) :
    (pollutedMeasure p q).real {ξ | ¬ IsGoodBox n p z ξ} =
      (pollutedMeasure p q).real {ξ | ¬ IsGoodBox n p (0, 0) ξ} := by
  have hc (w : ℤ × ℤ) :
      (pollutedMeasure p q).real {ξ | ¬ IsGoodBox n p w ξ} =
        1 - (pollutedMeasure p q).real {ξ | IsGoodBox n p w ξ} :=
    probReal_compl_eq_one_sub (measurableSet_isGoodBox n p w)
  rw [hc z, hc (0, 0), pollutedMeasure_real_isGoodBox]

/-! ### Logarithmic scale parameter and Lemma 3.3 (`main.tex:697-757`) -/

/-- Scale parameter $n(p) = \lfloor \log \log p^{-1} \rfloor$ (`main.tex:698`). -/
noncomputable def goodParamN (p : ℝ) : ℝ :=
  (⌊Real.log (Real.log p⁻¹)⌋₊ : ℝ)

lemma goodParamN_def (p : ℝ) : goodParamN p = (⌊Real.log (Real.log p⁻¹)⌋₊ : ℝ) := by rfl

private lemma nat_choose_le_pow (m k : ℕ) : m.choose k ≤ m ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : m.choose (k + 1) ≤ m.choose (k + 1) * (k + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
    have h2 : m.choose (k + 1) * (k + 1) = m.choose k * (m - k) := by
      rw [Nat.choose_succ_right_eq m k, mul_comm]
    calc m.choose (k + 1)
        ≤ m.choose (k + 1) * (k + 1) := h1
      _ = m.choose k * (m - k) := h2
      _ ≤ m ^ k * m := Nat.mul_le_mul ih (Nat.sub_le m k)
      _ = m ^ (k + 1) := (pow_succ m k).symm

private lemma le_two_pow_real (k : ℕ) : (k : ℝ) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · norm_num
    · push_cast at ih ⊢
      rw [pow_succ]
      linarith

private lemma one_sub_pow_le_exp_neg {p : ℝ} (hp1 : p ≤ 1) (m : ℕ) :
    (1 - p) ^ m ≤ Real.exp (-(m : ℝ) * p) := by
  calc (1 - p) ^ m
      ≤ (Real.exp (-p)) ^ m := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg p) m
    _ = Real.exp ((m : ℝ) * (-p)) := (Real.exp_nat_mul (-p) m).symm
    _ = Real.exp (-(m : ℝ) * p) := by ring_nf

private lemma mul_log_inv_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    p * Real.log p⁻¹ ≤ 1 := by
  have hp_inv : 1 ≤ p⁻¹ := one_le_inv₀ hp0 |>.mpr hp1
  have hexp : Real.log p⁻¹ ≤ p⁻¹ := by
    have := Real.add_one_le_exp (Real.log p⁻¹)
    rw [Real.exp_log (inv_pos.mpr hp0)] at this
    linarith
  calc p * Real.log p⁻¹ ≤ p * p⁻¹ := mul_le_mul_of_nonneg_left hexp hp0.le
    _ = 1 := mul_inv_cancel₀ hp0.ne'

private lemma mul_log_inv_pow_five_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    p * (Real.log p⁻¹) ^ 5 ≤ 3125 := by
  set L := Real.log p⁻¹
  have hL : 0 ≤ L := Real.log_nonneg (one_le_inv₀ hp0 |>.mpr hp1)
  have h1 : L / 5 ≤ Real.exp (L / 5) := by
    linarith [Real.add_one_le_exp (L / 5)]
  have h5 : (L / 5) ^ 5 ≤ p⁻¹ := by
    calc (L / 5) ^ 5 ≤ (Real.exp (L / 5)) ^ 5 := pow_le_pow_left₀ (by positivity) h1 5
      _ = Real.exp ((5 : ℝ) * (L / 5)) := (Real.exp_nat_mul (L / 5) 5).symm
      _ = Real.exp L := by ring_nf
      _ = p⁻¹ := Real.exp_log (inv_pos.mpr hp0)
  have hmul : p * (L / 5) ^ 5 ≤ 1 := by
    calc p * (L / 5) ^ 5 ≤ p * p⁻¹ := mul_le_mul_of_nonneg_left h5 hp0.le
      _ = 1 := mul_inv_cancel₀ hp0.ne'
  linarith [show p * (L / 5) ^ 5 = p * L ^ 5 / 3125 by ring]

private lemma pollutedMeasure_real_closed_and_all_not_occupied {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) {x : ℤ × ℤ} {A : Finset (ℤ × ℤ)} (hx : x ∉ A) :
    (pollutedMeasure p q).real {ξ | ξ x = .closed ∧ ∀ y ∈ A, ξ y ≠ .occupied} =
      q * (1 - p) ^ A.card := by
  let f : (ℤ × ℤ) → Set SiteState := fun y ↦ if y = x then {.closed} else {.occupied}ᶜ
  have heq : {ξ : (ℤ × ℤ) → SiteState | ξ x = .closed ∧ ∀ y ∈ A, ξ y ≠ .occupied} =
      {ξ | ∀ y ∈ insert x A, ξ y ∈ f y} := by
    ext ξ
    simp only [Set.mem_ofPred, Finset.mem_insert, forall_eq_or_imp, f, ↓reduceIte,
      Set.mem_singleton_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun y hy ↦ ?_
    have hyx : y ≠ x := fun h ↦ hx (h ▸ hy)
    simp [hyx]
  rw [heq, pollutedMeasure_real_cylinder, Finset.prod_insert hx]
  have hfx : (pollutedSiteMeasure p q).real (f x) = q := by
    simp [f, pollutedSiteMeasure_real_closed hp hq hpq]
  have hfA : ∏ y ∈ A, (pollutedSiteMeasure p q).real (f y) = (1 - p) ^ A.card := by
    calc ∏ y ∈ A, (pollutedSiteMeasure p q).real (f y)
        = ∏ _y ∈ A, (1 - p) := Finset.prod_congr rfl fun y hy ↦ by
            have hyx : y ≠ x := fun h ↦ hx (h ▸ hy)
            simp [f, hyx, pollutedSiteMeasure_real_compl_occupied hp hq hpq]
      _ = (1 - p) ^ A.card := by simp
  rw [hfx, hfA]

private lemma pollutedMeasure_real_pair_closed {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) {u v : ℤ × ℤ} (huv : u ≠ v) :
    (pollutedMeasure p q).real {ξ | ξ u = .closed ∧ ξ v = .closed} = q ^ 2 := by
  have heq : {ξ : (ℤ × ℤ) → SiteState | ξ u = .closed ∧ ξ v = .closed} =
      {ξ | ∀ w ∈ ({u, v} : Finset (ℤ × ℤ)), ξ w = .closed} := by
    ext ξ; simp
  rw [heq, pollutedMeasure_real_all_closed hp hq hpq, Finset.card_pair huv]

/-! ### Failure event decomposition at the origin square -/

private def failG1 (n p : ℝ) : Set ((ℤ × ℤ) → SiteState) :=
  {ξ | let S := rectFinset 0 0 (goodBoxSide n p) (goodBoxSide n p)
    ¬ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ξ u = .closed → ξ v = .closed →
      2 * goodRadius n p < lInfDistZ2 u v)}

private def failG2 (n p : ℝ) : Set ((ℤ × ℤ) → SiteState) :=
  {ξ | let S := rectFinset 0 0 (goodBoxSide n p) (goodBoxSide n p)
    ¬ (∀ x ∈ S, ξ x = .closed →
      (∃ d ∈ Finset.Icc (1 : ℕ) (goodRadius n p),
        (x.1 + (d : ℤ), x.2) ∈ S ∧ ξ (x.1 + (d : ℤ), x.2) = .occupied) ∧
      (∃ d ∈ Finset.Icc (1 : ℕ) (goodRadius n p),
        (x.1 - (d : ℤ), x.2) ∈ S ∧ ξ (x.1 - (d : ℤ), x.2) = .occupied) ∧
      (∃ d ∈ Finset.Icc (1 : ℕ) (goodRadius n p),
        (x.1, x.2 + (d : ℤ)) ∈ S ∧ ξ (x.1, x.2 + (d : ℤ)) = .occupied) ∧
      (∃ d ∈ Finset.Icc (1 : ℕ) (goodRadius n p),
        (x.1, x.2 - (d : ℤ)) ∈ S ∧ ξ (x.1, x.2 - (d : ℤ)) = .occupied))}

private def failG3 (n p : ℝ) : Set ((ℤ × ℤ) → SiteState) :=
  {ξ | let S := rectFinset 0 0 (goodBoxSide n p) (goodBoxSide n p)
    ¬ (1 ≤ goodIntervalLen p →
      (∀ x y : ℤ, rectFinset x y (goodIntervalLen p) 1 ⊆ S →
        ∃ u ∈ rectFinset x y (goodIntervalLen p) 1, ξ u = .occupied) ∧
      (∀ x y : ℤ, rectFinset x y 1 (goodIntervalLen p) ⊆ S →
        ∃ u ∈ rectFinset x y 1 (goodIntervalLen p), ξ u = .occupied))}

private def failG4 (n p : ℝ) : Set ((ℤ × ℤ) → SiteState) :=
  {ξ | let S := rectFinset 0 0 (goodBoxSide n p) (goodBoxSide n p)
    ¬ (1 ≤ goodBoxSide n p → 1 ≤ goodStripHeight n p →
      (∀ x y : ℤ, rectFinset x y (goodBoxSide n p) (goodStripHeight n p) ⊆ S →
        (((rectFinset x y (goodBoxSide n p) (goodStripHeight n p)).filter
          fun u ↦ ξ u = .closed).card : ℝ) ≤ n / 4) ∧
      (∀ x y : ℤ, rectFinset x y (goodStripHeight n p) (goodBoxSide n p) ⊆ S →
        (((rectFinset x y (goodStripHeight n p) (goodBoxSide n p)).filter
          fun u ↦ ξ u = .closed).card : ℝ) ≤ n / 4))}

private def failG5 (n p : ℝ) : Set ((ℤ × ℤ) → SiteState) :=
  {ξ | let S := rectFinset 0 0 (goodBoxSide n p) (goodBoxSide n p)
    ¬ (∀ x ∈ S, ξ x = .closed →
      0 + 2 * (goodRadius n p : ℤ) < x.1 ∧
      x.1 + 2 * (goodRadius n p : ℤ) < 0 + (goodBoxSide n p : ℤ) - 1 ∧
      0 + 2 * (goodRadius n p : ℤ) < x.2 ∧
      x.2 + 2 * (goodRadius n p : ℤ) < 0 + (goodBoxSide n p : ℤ) - 1)}

private def failG6 (n p : ℝ) : Set ((ℤ × ℤ) → SiteState) :=
  {ξ | let S := rectFinset 0 0 (goodBoxSide n p) (goodBoxSide n p)
    ¬ (∀ u ∈ S, ∀ v ∈ S, ξ u = .closed → ξ v = .closed → (u.1 = v.1 ∨ u.2 = v.2) → u = v)}

private lemma not_isGoodSquare_subset_failures (n p : ℝ) :
    {ξ | ¬ IsGoodSquare n p 0 0 ξ} ⊆
      failG5 n p ∪ failG1 n p ∪ (failG2 n p \ failG5 n p) ∪
        failG3 n p ∪ failG4 n p ∪ failG6 n p := by
  intro ξ hnot
  by_cases h5 : ξ ∈ failG5 n p
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h5))))
  by_cases h1 : ξ ∈ failG1 n p
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1))))
  by_cases h2 : ξ ∈ failG2 n p
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h2, h5⟩)))
  by_cases h3 : ξ ∈ failG3 n p
  · exact Or.inl (Or.inl (Or.inr h3))
  by_cases h4 : ξ ∈ failG4 n p
  · exact Or.inl (Or.inr h4)
  by_cases h6 : ξ ∈ failG6 n p
  · exact Or.inr h6
  exfalso
  exact hnot ⟨not_not.mp h1, not_not.mp h2, not_not.mp h3,
    not_not.mp h4, not_not.mp h5, not_not.mp h6⟩

/-! ### Individual union-bound estimates for `(G1)`–`(G6)` -/

private lemma prob_failG5_le {n p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    (pollutedMeasure p q).real (failG5 n p) ≤
      (4 * goodBoxSide n p * (2 * goodRadius n p + 1) : ℝ) * q := by
  set N := goodBoxSide n p
  set r := goodRadius n p
  let R₁ := rectFinset 0 0 (2 * r + 1) N
  let R₂ := rectFinset ((N : ℤ) - 1 - 2 * (r : ℤ)) 0 (2 * r + 1) N
  let R₃ := rectFinset 0 0 N (2 * r + 1)
  let R₄ := rectFinset 0 ((N : ℤ) - 1 - 2 * (r : ℤ)) N (2 * r + 1)
  let B₅ := R₁ ∪ R₂ ∪ R₃ ∪ R₄
  have hsub : failG5 n p ⊆ ⋃ x ∈ B₅, {ξ | ξ x = .closed} := by
    intro ξ hξ
    simp only [failG5, Set.mem_ofPred] at hξ
    push Not at hξ
    obtain ⟨x, hxS, hxc, hbd⟩ := hξ
    rw [mem_rectFinset_iff] at hxS
    refine Set.mem_biUnion (Finset.mem_coe.mpr ?_) hxc
    simp only [B₅, R₁, R₂, R₃, R₄, Finset.mem_union, mem_rectFinset_iff]
    by_cases h1 : x.1 ≤ 2 * (r : ℤ)
    · left; left; left; omega
    by_cases h2 : (N : ℤ) - 1 - 2 * (r : ℤ) ≤ x.1
    · left; left; right; omega
    by_cases h3 : x.2 ≤ 2 * (r : ℤ)
    · left; right; omega
    · right; omega
  have hcard : B₅.card ≤ 4 * N * (2 * r + 1) := by
    calc B₅.card
        ≤ (R₁ ∪ R₂ ∪ R₃).card + R₄.card := Finset.card_union_le _ _
      _ ≤ (R₁ ∪ R₂).card + R₃.card + R₄.card := by
          linarith [Finset.card_union_le (R₁ ∪ R₂) R₃]
      _ ≤ R₁.card + R₂.card + R₃.card + R₄.card := by
          linarith [Finset.card_union_le R₁ R₂]
      _ = 4 * N * (2 * r + 1) := by
          simp only [R₁, R₂, R₃, R₄, card_rectFinset]; ring
  calc (pollutedMeasure p q).real (failG5 n p)
      ≤ (pollutedMeasure p q).real (⋃ x ∈ B₅, {ξ | ξ x = .closed}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ x ∈ B₅, (pollutedMeasure p q).real {ξ | ξ x = .closed} :=
        measureReal_biUnion_finset_le B₅ _
    _ = ∑ _x ∈ B₅, q := Finset.sum_congr rfl fun x _ ↦ by
        have hev := pollutedMeasure_real_eval (p := p) (q := q) x {.closed}
        simpa [pollutedSiteMeasure_real_closed hp hq hpq] using hev
    _ = (B₅.card : ℝ) * q := by simp
    _ ≤ (4 * N * (2 * r + 1) : ℝ) * q :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hq

private lemma prob_failG1_le {n p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    (pollutedMeasure p q).real (failG1 n p) ≤
      (goodBoxSide n p : ℝ) ^ 2 * (4 * goodRadius n p + 1 : ℝ) ^ 2 * q ^ 2 := by
  set N := goodBoxSide n p
  set r := goodRadius n p
  set S := rectFinset 0 0 N N
  let nbhd (u : ℤ × ℤ) : Finset (ℤ × ℤ) :=
    (rectFinset (u.1 - 2 * (r : ℤ)) (u.2 - 2 * (r : ℤ)) (4 * r + 1) (4 * r + 1)).erase u
  have hsub : failG1 n p ⊆ ⋃ u ∈ S, ⋃ v ∈ nbhd u, {ξ | ξ u = .closed ∧ ξ v = .closed} := by
    intro ξ hξ
    simp only [failG1, Set.mem_ofPred] at hξ
    push Not at hξ
    obtain ⟨u, huS, v, hvS, huv, hcu, hcv, hdist⟩ := hξ
    rw [lInfDistZ2_le_iff] at hdist
    refine Set.mem_biUnion huS (Set.mem_biUnion (Finset.mem_coe.mpr ?_) ⟨hcu, hcv⟩)
    rw [Finset.mem_erase, mem_rectFinset_iff]
    refine ⟨huv.symm, ?_⟩
    omega
  calc (pollutedMeasure p q).real (failG1 n p)
      ≤ (pollutedMeasure p q).real
          (⋃ u ∈ S, ⋃ v ∈ nbhd u, {ξ | ξ u = .closed ∧ ξ v = .closed}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ u ∈ S, (pollutedMeasure p q).real
          (⋃ v ∈ nbhd u, {ξ | ξ u = .closed ∧ ξ v = .closed}) :=
        measureReal_biUnion_finset_le S _
    _ ≤ ∑ u ∈ S, ∑ v ∈ nbhd u,
          (pollutedMeasure p q).real {ξ | ξ u = .closed ∧ ξ v = .closed} :=
        Finset.sum_le_sum fun u _ ↦ measureReal_biUnion_finset_le (nbhd u) _
    _ = ∑ u ∈ S, ∑ _v ∈ nbhd u, q ^ 2 :=
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v hv ↦
          pollutedMeasure_real_pair_closed hp hq hpq (Finset.ne_of_mem_erase hv).symm
    _ ≤ ∑ _u ∈ S, ((4 * r + 1 : ℝ) ^ 2 * q ^ 2) :=
        Finset.sum_le_sum fun u _ ↦ by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hc : (nbhd u).card ≤ (4 * r + 1) ^ 2 := by
            calc (nbhd u).card
                ≤ (rectFinset (u.1 - 2 * (r : ℤ)) (u.2 - 2 * (r : ℤ))
                    (4 * r + 1) (4 * r + 1)).card := Finset.card_erase_le
              _ = (4 * r + 1) ^ 2 := by rw [card_rectFinset, sq]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg q)
    _ = (N : ℝ) ^ 2 * (4 * r + 1 : ℝ) ^ 2 * q ^ 2 := by
        simp [S, card_rectFinset, sq]; ring

private lemma prob_failG2_sdiff_failG5_le {n p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    (pollutedMeasure p q).real (failG2 n p \ failG5 n p) ≤
      4 * (goodBoxSide n p : ℝ) ^ 2 * q * (1 - p) ^ (goodRadius n p) := by
  set N := goodBoxSide n p
  set r := goodRadius n p
  set S := rectFinset 0 0 N N
  let armE (x : ℤ × ℤ) := rectFinset (x.1 + 1) x.2 r 1
  let armW (x : ℤ × ℤ) := rectFinset (x.1 - (r : ℤ)) x.2 r 1
  let armN (x : ℤ × ℤ) := rectFinset x.1 (x.2 + 1) 1 r
  let armS (x : ℤ × ℤ) := rectFinset x.1 (x.2 - (r : ℤ)) 1 r
  let ev (x : ℤ × ℤ) (A : Finset (ℤ × ℤ)) : Set ((ℤ × ℤ) → SiteState) :=
    {ξ | ξ x = .closed ∧ ∀ y ∈ A, ξ y ≠ .occupied}
  have hsub : failG2 n p \ failG5 n p ⊆
      ⋃ x ∈ S, (ev x (armE x) ∪ ev x (armW x) ∪ ev x (armN x) ∪ ev x (armS x)) := by
    rintro ξ ⟨h2, h5⟩
    have hg5 : ∀ x ∈ S, ξ x = .closed →
        0 + 2 * (r : ℤ) < x.1 ∧ x.1 + 2 * (r : ℤ) < 0 + (N : ℤ) - 1 ∧
        0 + 2 * (r : ℤ) < x.2 ∧ x.2 + 2 * (r : ℤ) < 0 + (N : ℤ) - 1 := not_not.mp h5
    simp only [failG2, Set.mem_ofPred] at h2
    push Not at h2
    obtain ⟨x, hxS, hxc, hfail⟩ := h2
    have hm := hg5 x hxS hxc
    have hxS' := mem_rectFinset_iff.mp hxS
    refine Set.mem_biUnion hxS ?_
    by_cases hE : ∃ d ∈ Finset.Icc 1 r,
        (x.1 + (d : ℤ), x.2) ∈ S ∧ ξ (x.1 + (d : ℤ), x.2) = .occupied
    · by_cases hW : ∃ d ∈ Finset.Icc 1 r,
          (x.1 - (d : ℤ), x.2) ∈ S ∧ ξ (x.1 - (d : ℤ), x.2) = .occupied
      · by_cases hN : ∃ d ∈ Finset.Icc 1 r,
            (x.1, x.2 + (d : ℤ)) ∈ S ∧ ξ (x.1, x.2 + (d : ℤ)) = .occupied
        · have hS := hfail hE hW hN
          right
          refine ⟨hxc, fun u hu ho ↦ ?_⟩
          rw [mem_rectFinset_iff] at hu
          have hd : (x.2 - u.2).toNat ∈ Finset.Icc 1 r := by rw [Finset.mem_Icc]; omega
          have hmS : (x.1, x.2 - ↑(x.2 - u.2).toNat) ∈ S := by rw [mem_rectFinset_iff]; omega
          have heq : (x.1, x.2 - ↑(x.2 - u.2).toNat) = u := Prod.ext (by omega) (by omega)
          exact hS _ hd hmS (heq.symm ▸ ho)
        · left; right
          refine ⟨hxc, fun u hu ho ↦ hN ⟨(u.2 - x.2).toNat, ?_, ?_, ?_⟩⟩
          · rw [mem_rectFinset_iff] at hu; rw [Finset.mem_Icc]; omega
          · rw [mem_rectFinset_iff] at hu ⊢; omega
          · rw [mem_rectFinset_iff] at hu
            have : (x.1, x.2 + ↑(u.2 - x.2).toNat) = u := Prod.ext (by omega) (by omega)
            rw [this]; exact ho
      · left; left; right
        refine ⟨hxc, fun u hu ho ↦ hW ⟨(x.1 - u.1).toNat, ?_, ?_, ?_⟩⟩
        · rw [mem_rectFinset_iff] at hu; rw [Finset.mem_Icc]; omega
        · rw [mem_rectFinset_iff] at hu ⊢; omega
        · rw [mem_rectFinset_iff] at hu
          have : (x.1 - ↑(x.1 - u.1).toNat, x.2) = u := Prod.ext (by omega) (by omega)
          rw [this]; exact ho
    · left; left; left
      refine ⟨hxc, fun u hu ho ↦ hE ⟨(u.1 - x.1).toNat, ?_, ?_, ?_⟩⟩
      · rw [mem_rectFinset_iff] at hu; rw [Finset.mem_Icc]; omega
      · rw [mem_rectFinset_iff] at hu ⊢; omega
      · rw [mem_rectFinset_iff] at hu
        have : (x.1 + ↑(u.1 - x.1).toNat, x.2) = u := Prod.ext (by omega) (by omega)
        rw [this]; exact ho
  have harm_prob (x : ℤ × ℤ) :
      (pollutedMeasure p q).real
        (ev x (armE x) ∪ ev x (armW x) ∪ ev x (armN x) ∪ ev x (armS x)) ≤
          4 * (q * (1 - p) ^ r) := by
    have pE : (pollutedMeasure p q).real (ev x (armE x)) = q * (1 - p) ^ r := by
      rw [pollutedMeasure_real_closed_and_all_not_occupied hp hq hpq
        (by simp [armE, mem_rectFinset_iff]), card_rectFinset, mul_one]
    have pW : (pollutedMeasure p q).real (ev x (armW x)) = q * (1 - p) ^ r := by
      rw [pollutedMeasure_real_closed_and_all_not_occupied hp hq hpq
        (by simp [armW, mem_rectFinset_iff]), card_rectFinset, mul_one]
    have pN : (pollutedMeasure p q).real (ev x (armN x)) = q * (1 - p) ^ r := by
      rw [pollutedMeasure_real_closed_and_all_not_occupied hp hq hpq
        (by simp [armN, mem_rectFinset_iff]), card_rectFinset, one_mul]
    have pS : (pollutedMeasure p q).real (ev x (armS x)) = q * (1 - p) ^ r := by
      rw [pollutedMeasure_real_closed_and_all_not_occupied hp hq hpq
        (by simp [armS, mem_rectFinset_iff]), card_rectFinset, one_mul]
    calc (pollutedMeasure p q).real
          (ev x (armE x) ∪ ev x (armW x) ∪ ev x (armN x) ∪ ev x (armS x))
        ≤ (pollutedMeasure p q).real (ev x (armE x) ∪ ev x (armW x) ∪ ev x (armN x)) +
            (pollutedMeasure p q).real (ev x (armS x)) := measureReal_union_le _ _
      _ ≤ (pollutedMeasure p q).real (ev x (armE x) ∪ ev x (armW x)) +
            (pollutedMeasure p q).real (ev x (armN x)) +
            (pollutedMeasure p q).real (ev x (armS x)) := by
          linarith [measureReal_union_le (μ := pollutedMeasure p q) (ev x (armE x) ∪ ev x (armW x))
            (ev x (armN x))]
      _ ≤ (pollutedMeasure p q).real (ev x (armE x)) +
            (pollutedMeasure p q).real (ev x (armW x)) +
            (pollutedMeasure p q).real (ev x (armN x)) +
            (pollutedMeasure p q).real (ev x (armS x)) := by
          linarith [measureReal_union_le (μ := pollutedMeasure p q) (ev x (armE x)) (ev x (armW x))]
      _ = 4 * (q * (1 - p) ^ r) := by rw [pE, pW, pN, pS]; ring
  calc (pollutedMeasure p q).real (failG2 n p \ failG5 n p)
      ≤ (pollutedMeasure p q).real
          (⋃ x ∈ S, (ev x (armE x) ∪ ev x (armW x) ∪ ev x (armN x) ∪ ev x (armS x))) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ x ∈ S, (pollutedMeasure p q).real
          (ev x (armE x) ∪ ev x (armW x) ∪ ev x (armN x) ∪ ev x (armS x)) :=
        measureReal_biUnion_finset_le S _
    _ ≤ ∑ _x ∈ S, 4 * (q * (1 - p) ^ r) := Finset.sum_le_sum fun x _ ↦ harm_prob x
    _ = 4 * (N : ℝ) ^ 2 * q * (1 - p) ^ r := by simp [S, card_rectFinset, sq]; ring

private lemma prob_failG3_le {n p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    (pollutedMeasure p q).real (failG3 n p) ≤
      2 * (goodBoxSide n p : ℝ) ^ 2 * (1 - p) ^ (goodIntervalLen p) := by
  set N := goodBoxSide n p
  set L₃ := goodIntervalLen p
  set S := rectFinset 0 0 N N
  have hsub : failG3 n p ⊆
      (⋃ z ∈ S, {ξ | ∀ u ∈ rectFinset z.1 z.2 L₃ 1, ξ u ≠ .occupied}) ∪
      (⋃ z ∈ S, {ξ | ∀ u ∈ rectFinset z.1 z.2 1 L₃, ξ u ≠ .occupied}) := by
    intro ξ hξ
    simp only [failG3, Set.mem_ofPred, not_imp, not_and_or] at hξ
    obtain ⟨hL₃, hH | hV⟩ := hξ
    · push Not at hH
      obtain ⟨x, y, hsubH, hno⟩ := hH
      have hxy : (x, y) ∈ S := hsubH (by rw [mem_rectFinset_iff]; omega)
      exact Or.inl (Set.mem_biUnion hxy hno)
    · push Not at hV
      obtain ⟨x, y, hsubV, hno⟩ := hV
      have hxy : (x, y) ∈ S := hsubV (by rw [mem_rectFinset_iff]; omega)
      exact Or.inr (Set.mem_biUnion hxy hno)
  have hH_le : (pollutedMeasure p q).real
      (⋃ z ∈ S, {ξ | ∀ u ∈ rectFinset z.1 z.2 L₃ 1, ξ u ≠ .occupied}) ≤
        (N : ℝ) ^ 2 * (1 - p) ^ L₃ := by
    calc (pollutedMeasure p q).real
          (⋃ z ∈ S, {ξ | ∀ u ∈ rectFinset z.1 z.2 L₃ 1, ξ u ≠ .occupied})
        ≤ ∑ z ∈ S, (pollutedMeasure p q).real
            {ξ | ∀ u ∈ rectFinset z.1 z.2 L₃ 1, ξ u ≠ .occupied} :=
          measureReal_biUnion_finset_le S _
      _ = ∑ _z ∈ S, (1 - p) ^ L₃ := Finset.sum_congr rfl fun z _ ↦ by
          rw [pollutedMeasure_real_all_not_occupied hp hq hpq, card_rectFinset, mul_one]
      _ = (N : ℝ) ^ 2 * (1 - p) ^ L₃ := by simp [S, card_rectFinset, sq]
  have hV_le : (pollutedMeasure p q).real
      (⋃ z ∈ S, {ξ | ∀ u ∈ rectFinset z.1 z.2 1 L₃, ξ u ≠ .occupied}) ≤
        (N : ℝ) ^ 2 * (1 - p) ^ L₃ := by
    calc (pollutedMeasure p q).real
          (⋃ z ∈ S, {ξ | ∀ u ∈ rectFinset z.1 z.2 1 L₃, ξ u ≠ .occupied})
        ≤ ∑ z ∈ S, (pollutedMeasure p q).real
            {ξ | ∀ u ∈ rectFinset z.1 z.2 1 L₃, ξ u ≠ .occupied} :=
          measureReal_biUnion_finset_le S _
      _ = ∑ _z ∈ S, (1 - p) ^ L₃ := Finset.sum_congr rfl fun z _ ↦ by
          rw [pollutedMeasure_real_all_not_occupied hp hq hpq, card_rectFinset, one_mul]
      _ = (N : ℝ) ^ 2 * (1 - p) ^ L₃ := by simp [S, card_rectFinset, sq]
  calc (pollutedMeasure p q).real (failG3 n p)
      ≤ (pollutedMeasure p q).real
          ((⋃ z ∈ S, {ξ | ∀ u ∈ rectFinset z.1 z.2 L₃ 1, ξ u ≠ .occupied}) ∪
           (⋃ z ∈ S, {ξ | ∀ u ∈ rectFinset z.1 z.2 1 L₃, ξ u ≠ .occupied})) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (pollutedMeasure p q).real
          (⋃ z ∈ S, {ξ | ∀ u ∈ rectFinset z.1 z.2 L₃ 1, ξ u ≠ .occupied}) +
        (pollutedMeasure p q).real
          (⋃ z ∈ S, {ξ | ∀ u ∈ rectFinset z.1 z.2 1 L₃, ξ u ≠ .occupied}) :=
        measureReal_union_le _ _
    _ ≤ 2 * (N : ℝ) ^ 2 * (1 - p) ^ L₃ := by linarith

private lemma prob_window_closed_ge_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (W : Finset (ℤ × ℤ)) (k : ℕ) :
    (pollutedMeasure p q).real {ξ | k ≤ (W.filter fun u ↦ ξ u = .closed).card} ≤
      ((W.card : ℝ) * q) ^ k := by
  have hsub : {ξ : (ℤ × ℤ) → SiteState | k ≤ (W.filter fun u ↦ ξ u = .closed).card} ⊆
      ⋃ T ∈ W.powersetCard k, {ξ | ∀ u ∈ T, ξ u = .closed} := by
    intro ξ hξ
    obtain ⟨T, hTW, hcard⟩ := Finset.exists_subset_card_eq hξ
    refine Set.mem_biUnion (Finset.mem_coe.mpr ?_) fun u hu ↦ (Finset.mem_filter.mp (hTW hu)).2
    exact Finset.mem_powersetCard.mpr ⟨hTW.trans (Finset.filter_subset _ W), hcard⟩
  calc (pollutedMeasure p q).real {ξ | k ≤ (W.filter fun u ↦ ξ u = .closed).card}
      ≤ (pollutedMeasure p q).real (⋃ T ∈ W.powersetCard k, {ξ | ∀ u ∈ T, ξ u = .closed}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ T ∈ W.powersetCard k, (pollutedMeasure p q).real {ξ | ∀ u ∈ T, ξ u = .closed} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ _T ∈ W.powersetCard k, q ^ k := Finset.sum_congr rfl fun T hT ↦ by
        rw [pollutedMeasure_real_all_closed hp hq hpq, (Finset.mem_powersetCard.mp hT).2]
    _ = (W.card.choose k : ℝ) * q ^ k := by simp [Finset.card_powersetCard]
    _ ≤ ((W.card : ℝ) ^ k) * q ^ k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast nat_choose_le_pow W.card k) (pow_nonneg hq k)
    _ = ((W.card : ℝ) * q) ^ k := (mul_pow (W.card : ℝ) q k).symm

private lemma prob_failG4_le {n p q : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) :
    (pollutedMeasure p q).real (failG4 n p) ≤
      2 * ((goodBoxSide n p / goodStripHeight n p + 1 : ℕ) : ℝ) *
        ((2 * goodBoxSide n p * goodStripHeight n p : ℝ) * q) ^ (⌊n / 4⌋₊ + 1) := by
  set N := goodBoxSide n p
  set H₁ := goodStripHeight n p
  set S := rectFinset 0 0 N N
  set M_cov := N / H₁ + 1
  set k := ⌊n / 4⌋₊ + 1
  let horizWin (j : ℕ) := rectFinset 0 ((j * H₁ : ℕ) : ℤ) N (2 * H₁)
  let vertWin (j : ℕ) := rectFinset ((j * H₁ : ℕ) : ℤ) 0 (2 * H₁) N
  have hsub : failG4 n p ⊆
      (⋃ j ∈ Finset.range M_cov, {ξ | k ≤ ((horizWin j).filter fun u ↦ ξ u = .closed).card}) ∪
      (⋃ j ∈ Finset.range M_cov, {ξ | k ≤ ((vertWin j).filter fun u ↦ ξ u = .closed).card}) := by
    intro ξ hξ
    simp only [failG4, Set.mem_ofPred, not_imp, not_and_or] at hξ
    obtain ⟨hN, hH₁, hH | hV⟩ := hξ
    · push Not at hH
      obtain ⟨x, y, hsubH, hgt⟩ := hH
      have h00 : (x, y) ∈ S := hsubH (by rw [mem_rectFinset_iff]; omega)
      have htop : (x + (N : ℤ) - 1, y + (H₁ : ℤ) - 1) ∈ S :=
        hsubH (by rw [mem_rectFinset_iff]; omega)
      rw [mem_rectFinset_iff] at h00 htop
      have hx0 : x = 0 := by omega
      have hy_nonneg : 0 ≤ y := by omega
      have hy_le : y.toNat ≤ N := by omega
      let j := y.toNat / H₁
      have hj_mem : j ∈ Finset.range M_cov :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hy_le))
      have hj_lo : j * H₁ ≤ y.toNat := Nat.div_mul_le_self y.toNat H₁
      have hj_hi : y.toNat < j * H₁ + H₁ := by
        calc y.toNat < H₁ * (y.toNat / H₁ + 1) := Nat.lt_mul_div_succ y.toNat (by omega)
          _ = j * H₁ + H₁ := by dsimp [j]; ring
      have hcov : rectFinset x y N H₁ ⊆ horizWin j := by
        intro u hu
        rw [mem_rectFinset_iff] at hu ⊢
        refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      have hcard_le : ((rectFinset x y N H₁).filter fun u ↦ ξ u = .closed).card ≤
          ((horizWin j).filter fun u ↦ ξ u = .closed).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hcov)
      have hk_le : k ≤ ((horizWin j).filter fun u ↦ ξ u = .closed).card := by
        by_contra hlt
        have hle_fl : ((horizWin j).filter fun u ↦ ξ u = .closed).card ≤ ⌊n / 4⌋₊ := by omega
        have h1 : (((horizWin j).filter fun u ↦ ξ u = .closed).card : ℝ) ≤ n / 4 :=
          (Nat.cast_le.mpr hle_fl).trans (Nat.floor_le (by positivity))
        have h2 : (((rectFinset x y N H₁).filter fun u ↦ ξ u = .closed).card : ℝ) ≤
            (((horizWin j).filter fun u ↦ ξ u = .closed).card : ℝ) :=
          Nat.cast_le.mpr hcard_le
        linarith
      exact Or.inl (Set.mem_biUnion hj_mem hk_le)
    · push Not at hV
      obtain ⟨x, y, hsubV, hgt⟩ := hV
      have h00 : (x, y) ∈ S := hsubV (by rw [mem_rectFinset_iff]; omega)
      have htop : (x + (H₁ : ℤ) - 1, y + (N : ℤ) - 1) ∈ S :=
        hsubV (by rw [mem_rectFinset_iff]; omega)
      rw [mem_rectFinset_iff] at h00 htop
      have hy0 : y = 0 := by omega
      have hx_nonneg : 0 ≤ x := by omega
      have hx_le : x.toNat ≤ N := by omega
      let j := x.toNat / H₁
      have hj_mem : j ∈ Finset.range M_cov :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hx_le))
      have hj_lo : j * H₁ ≤ x.toNat := Nat.div_mul_le_self x.toNat H₁
      have hj_hi : x.toNat < j * H₁ + H₁ := by
        calc x.toNat < H₁ * (x.toNat / H₁ + 1) := Nat.lt_mul_div_succ x.toNat (by omega)
          _ = j * H₁ + H₁ := by dsimp [j]; ring
      have hcov : rectFinset x y H₁ N ⊆ vertWin j := by
        intro u hu
        rw [mem_rectFinset_iff] at hu ⊢
        refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      have hcard_le : ((rectFinset x y H₁ N).filter fun u ↦ ξ u = .closed).card ≤
          ((vertWin j).filter fun u ↦ ξ u = .closed).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hcov)
      have hk_le : k ≤ ((vertWin j).filter fun u ↦ ξ u = .closed).card := by
        by_contra hlt
        have hle_fl : ((vertWin j).filter fun u ↦ ξ u = .closed).card ≤ ⌊n / 4⌋₊ := by omega
        have h1 : (((vertWin j).filter fun u ↦ ξ u = .closed).card : ℝ) ≤ n / 4 :=
          (Nat.cast_le.mpr hle_fl).trans (Nat.floor_le (by positivity))
        have h2 : (((rectFinset x y H₁ N).filter fun u ↦ ξ u = .closed).card : ℝ) ≤
            (((vertWin j).filter fun u ↦ ξ u = .closed).card : ℝ) :=
          Nat.cast_le.mpr hcard_le
        linarith
      exact Or.inr (Set.mem_biUnion hj_mem hk_le)
  have hH_sum : (pollutedMeasure p q).real
      (⋃ j ∈ Finset.range M_cov, {ξ | k ≤ ((horizWin j).filter fun u ↦ ξ u = .closed).card}) ≤
        (M_cov : ℝ) * ((2 * N * H₁ : ℝ) * q) ^ k := by
    calc (pollutedMeasure p q).real
          (⋃ j ∈ Finset.range M_cov, {ξ | k ≤ ((horizWin j).filter fun u ↦ ξ u = .closed).card})
        ≤ ∑ j ∈ Finset.range M_cov, (pollutedMeasure p q).real
            {ξ | k ≤ ((horizWin j).filter fun u ↦ ξ u = .closed).card} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.range M_cov, ((2 * N * H₁ : ℝ) * q) ^ k :=
          Finset.sum_le_sum fun j _ ↦ by
            have h := prob_window_closed_ge_le hp hq hpq (horizWin j) k
            have hc : ((horizWin j).card : ℝ) = 2 * N * H₁ := by
              simp [horizWin, card_rectFinset]; ring
            rwa [hc] at h
      _ = (M_cov : ℝ) * ((2 * N * H₁ : ℝ) * q) ^ k := by simp
  have hV_sum : (pollutedMeasure p q).real
      (⋃ j ∈ Finset.range M_cov, {ξ | k ≤ ((vertWin j).filter fun u ↦ ξ u = .closed).card}) ≤
        (M_cov : ℝ) * ((2 * N * H₁ : ℝ) * q) ^ k := by
    calc (pollutedMeasure p q).real
          (⋃ j ∈ Finset.range M_cov, {ξ | k ≤ ((vertWin j).filter fun u ↦ ξ u = .closed).card})
        ≤ ∑ j ∈ Finset.range M_cov, (pollutedMeasure p q).real
            {ξ | k ≤ ((vertWin j).filter fun u ↦ ξ u = .closed).card} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.range M_cov, ((2 * N * H₁ : ℝ) * q) ^ k :=
          Finset.sum_le_sum fun j _ ↦ by
            have h := prob_window_closed_ge_le hp hq hpq (vertWin j) k
            have hc : ((vertWin j).card : ℝ) = 2 * N * H₁ := by
              simp [vertWin, card_rectFinset]; ring
            rwa [hc] at h
      _ = (M_cov : ℝ) * ((2 * N * H₁ : ℝ) * q) ^ k := by simp
  calc (pollutedMeasure p q).real (failG4 n p)
      ≤ (pollutedMeasure p q).real
          ((⋃ j ∈ Finset.range M_cov,
              {ξ | k ≤ ((horizWin j).filter fun u ↦ ξ u = .closed).card}) ∪
           (⋃ j ∈ Finset.range M_cov,
              {ξ | k ≤ ((vertWin j).filter fun u ↦ ξ u = .closed).card})) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (pollutedMeasure p q).real
          (⋃ j ∈ Finset.range M_cov,
            {ξ | k ≤ ((horizWin j).filter fun u ↦ ξ u = .closed).card}) +
        (pollutedMeasure p q).real
          (⋃ j ∈ Finset.range M_cov,
            {ξ | k ≤ ((vertWin j).filter fun u ↦ ξ u = .closed).card}) :=
        measureReal_union_le _ _
    _ ≤ 2 * (M_cov : ℝ) * ((2 * N * H₁ : ℝ) * q) ^ k := by linarith

private lemma prob_failG6_le {n p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    (pollutedMeasure p q).real (failG6 n p) ≤
      2 * (goodBoxSide n p : ℝ) ^ 3 * q ^ 2 := by
  set N := goodBoxSide n p
  set S := rectFinset 0 0 N N
  let rowCol (u : ℤ × ℤ) : Finset (ℤ × ℤ) :=
    (rectFinset u.1 0 1 N ∪ rectFinset 0 u.2 N 1).erase u
  have hsub : failG6 n p ⊆ ⋃ u ∈ S, ⋃ v ∈ rowCol u, {ξ | ξ u = .closed ∧ ξ v = .closed} := by
    intro ξ hξ
    simp only [failG6, Set.mem_ofPred] at hξ
    push Not at hξ
    obtain ⟨u, huS, v, hvS, hcu, hcv, hrc, huv⟩ := hξ
    refine Set.mem_biUnion huS (Set.mem_biUnion (Finset.mem_coe.mpr ?_) ⟨hcu, hcv⟩)
    rw [Finset.mem_erase, Finset.mem_union, mem_rectFinset_iff, mem_rectFinset_iff]
    rw [mem_rectFinset_iff] at hvS
    refine ⟨huv.symm, ?_⟩
    rcases hrc with h1 | h2
    · left; omega
    · right; omega
  calc (pollutedMeasure p q).real (failG6 n p)
      ≤ (pollutedMeasure p q).real
          (⋃ u ∈ S, ⋃ v ∈ rowCol u, {ξ | ξ u = .closed ∧ ξ v = .closed}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ u ∈ S, (pollutedMeasure p q).real
          (⋃ v ∈ rowCol u, {ξ | ξ u = .closed ∧ ξ v = .closed}) :=
        measureReal_biUnion_finset_le S _
    _ ≤ ∑ u ∈ S, ∑ v ∈ rowCol u,
          (pollutedMeasure p q).real {ξ | ξ u = .closed ∧ ξ v = .closed} :=
        Finset.sum_le_sum fun u _ ↦ measureReal_biUnion_finset_le (rowCol u) _
    _ = ∑ u ∈ S, ∑ _v ∈ rowCol u, q ^ 2 :=
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v hv ↦
          pollutedMeasure_real_pair_closed hp hq hpq (Finset.ne_of_mem_erase hv).symm
    _ ≤ ∑ _u ∈ S, (2 * (N : ℝ) * q ^ 2) :=
        Finset.sum_le_sum fun u _ ↦ by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hc : (rowCol u).card ≤ 2 * N := by
            calc (rowCol u).card
                ≤ (rectFinset u.1 0 1 N ∪ rectFinset 0 u.2 N 1).card := Finset.card_erase_le
              _ ≤ (rectFinset u.1 0 1 N).card + (rectFinset 0 u.2 N 1).card :=
                  Finset.card_union_le _ _
              _ = 2 * N := by simp [card_rectFinset]; ring
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg q)
    _ = 2 * (N : ℝ) ^ 3 * q ^ 2 := by simp [S, card_rectFinset]; ring

/-! ### Combined asymptotic estimate and Lemma 3.3 -/

private lemma prob_not_isGoodBox_le_div_goodParamN {p q : ℝ} (z : ℤ × ℤ)
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hq0 : 0 ≤ q) (hpq : p + q ≤ 1)
    (hn16 : 16 ≤ goodParamN p) (hn_exp : 4 * Real.exp 4 ≤ goodParamN p)
    (hq_ub : q ≤ p ^ 2 / (Real.log (1 / p) * (goodParamN p) ^ 4)) :
    (pollutedMeasure p q).real {ξ | ¬ IsGoodBox (goodParamN p) p z ξ} ≤
      (103 + 6278 * Real.exp 1) / goodParamN p := by
  set n := goodParamN p with hn_def
  set L := Real.log p⁻¹ with hL_def
  have hp1 : p ≤ 1 := by linarith
  have hp_inv_ge2 : 2 ≤ p⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hp0]; norm_num; exact hp_half
  have hn_pos : 0 < n := by linarith
  have hn_ge1 : 1 ≤ n := by linarith
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hlogL_nonneg : 0 ≤ Real.log L := by
    by_contra hneg
    have hfl : ⌊Real.log L⌋₊ = 0 := Nat.floor_of_nonpos (not_le.mp hneg).le
    have : n = 0 := by rw [hn_def, goodParamN_def, ← hL_def, hfl]; norm_num
    linarith
  have hn_le_logL : n ≤ Real.log L := by
    rw [hn_def, goodParamN_def, ← hL_def]
    exact Nat.floor_le hlogL_nonneg
  have hlogL_lt : Real.log L < n + 1 := by
    rw [hn_def, goodParamN_def, ← hL_def]
    exact Nat.lt_floor_add_one _
  have hL_ge17 : 17 ≤ L := by
    have := Real.add_one_le_exp (Real.log L)
    rw [Real.exp_log hL_pos] at this
    linarith
  have hn_le_L : n ≤ L := by
    have hlog_le : Real.log L ≤ L := Real.log_le_self hL_pos.le
    linarith
  have hexp_neg_n : Real.exp (-n) ≤ Real.exp 1 / L := by
    calc Real.exp (-n)
        ≤ Real.exp (1 - Real.log L) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 1 / Real.exp (Real.log L) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, div_eq_mul_inv]
      _ = Real.exp 1 / L := by rw [Real.exp_log hL_pos]
  have hL_le_exp : L ≤ Real.exp (n + 1) := by
    calc L = Real.exp (Real.log L) := (Real.exp_log hL_pos).symm
      _ ≤ Real.exp (n + 1) := Real.exp_le_exp.mpr hlogL_lt.le
  have hq_ub' : q ≤ p ^ 2 / (L * n ^ 4) := by simpa [hL_def, one_div] using hq_ub
  set N := goodBoxSide n p with hN_def
  set r := goodRadius n p with hr_def
  set L₃ := goodIntervalLen p with hL₃_def
  set H₁ := goodStripHeight n p with hH₁_def
  have hN_le : (N : ℝ) ≤ n * p⁻¹ * L := by
    rw [hN_def, goodBoxSide_def, ← hL_def]
    exact Nat.floor_le (by positivity)
  have hr_ge : n / p ≤ (r : ℝ) := by
    rw [hr_def, goodRadius_def]; exact Nat.le_ceil _
  have hr_le : (r : ℝ) ≤ 2 * n * p⁻¹ := by
    have hlt : (r : ℝ) < n / p + 1 := by
      rw [hr_def, goodRadius_def]; exact Nat.ceil_lt_add_one (by positivity)
    have h1_le : 1 ≤ n / p := by
      rw [one_le_div hp0]; linarith
    calc (r : ℝ) ≤ n / p + 1 := hlt.le
      _ ≤ n / p + n / p := by linarith
      _ = 2 * n * p⁻¹ := by ring
  have h2r1_le : (2 * r + 1 : ℝ) ≤ 5 * n * p⁻¹ := by
    have : 1 ≤ n * p⁻¹ := by
      calc (1 : ℝ) ≤ 16 * 2 := by norm_num
        _ ≤ n * p⁻¹ := mul_le_mul hn16 hp_inv_ge2 (by positivity) (by positivity)
    linarith
  have h4r1_le : (4 * r + 1 : ℝ) ≤ 9 * n * p⁻¹ := by
    have : 1 ≤ n * p⁻¹ := by
      calc (1 : ℝ) ≤ 16 * 2 := by norm_num
        _ ≤ n * p⁻¹ := mul_le_mul hn16 hp_inv_ge2 (by positivity) (by positivity)
    linarith
  have hH₁_le : (H₁ : ℝ) ≤ n ^ 2 * p⁻¹ := by
    rw [hH₁_def, goodStripHeight_def]; exact Nat.floor_le (by positivity)
  have hH₁_ge : (1 / 2) * n ^ 2 * p⁻¹ ≤ (H₁ : ℝ) := by
    have hgt : n ^ 2 * p⁻¹ - 1 < (H₁ : ℝ) := by
      rw [hH₁_def, goodStripHeight_def]
      exact Nat.sub_one_lt_floor _
    have hbig : 2 ≤ n ^ 2 * p⁻¹ := by
      have : (16 : ℝ) ^ 2 * 2 ≤ n ^ 2 * p⁻¹ :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hn16 2) hp_inv_ge2 (by positivity)
          (by positivity)
      linarith
    linarith
  have hH₁_pos_real : 0 < (H₁ : ℝ) := by
    have : 0 < (1 / 2) * n ^ 2 * p⁻¹ := by positivity
    linarith
  have hprod_base : (n * p⁻¹ * L) * (n * p⁻¹) * q ≤ 1 / n ^ 2 := by
    calc (n * p⁻¹ * L) * (n * p⁻¹) * q
        ≤ (n * p⁻¹ * L) * (n * p⁻¹) * (p ^ 2 / (L * n ^ 4)) :=
          mul_le_mul_of_nonneg_left hq_ub' (by positivity)
      _ = 1 / n ^ 2 := by field_simp
  have h_inv_n2_le : 1 / n ^ 2 ≤ 1 / n := by
    rw [one_div_le_one_div (by positivity) hn_pos]
    nlinarith
  -- (1) Bound on failG5: ≤ 20 / n
  have bG5 : (pollutedMeasure p q).real (failG5 n p) ≤ 20 / n := by
    have h1 := prob_failG5_le (n := n) hp0.le hq0 hpq
    have h2 : (4 * N * (2 * r + 1) : ℝ) * q ≤ 20 * ((n * p⁻¹ * L) * (n * p⁻¹) * q) := by
      calc (4 * N * (2 * r + 1) : ℝ) * q
          = 4 * ((N : ℝ) * (2 * r + 1 : ℝ)) * q := by ring
        _ ≤ 4 * ((n * p⁻¹ * L) * (5 * n * p⁻¹)) * q := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hq0
            exact mul_le_mul hN_le h2r1_le (by positivity) (by positivity)
        _ = 20 * ((n * p⁻¹ * L) * (n * p⁻¹) * q) := by ring
    calc (pollutedMeasure p q).real (failG5 n p)
        ≤ 20 * ((n * p⁻¹ * L) * (n * p⁻¹) * q) := h1.trans h2
      _ ≤ 20 * (1 / n ^ 2) := mul_le_mul_of_nonneg_left hprod_base (by positivity)
      _ ≤ 20 * (1 / n) := mul_le_mul_of_nonneg_left h_inv_n2_le (by positivity)
      _ = 20 / n := by ring
  -- (2) Bound on failG1: ≤ 81 / n
  have bG1 : (pollutedMeasure p q).real (failG1 n p) ≤ 81 / n := by
    have h1 := prob_failG1_le (n := n) hp0.le hq0 hpq
    have hbase : (N : ℝ) * (4 * r + 1 : ℝ) * q ≤ 9 / n ^ 2 := by
      calc (N : ℝ) * (4 * r + 1 : ℝ) * q
          ≤ (n * p⁻¹ * L) * (9 * n * p⁻¹) * q := by
            refine mul_le_mul_of_nonneg_right ?_ hq0
            exact mul_le_mul hN_le h4r1_le (by positivity) (by positivity)
        _ = 9 * ((n * p⁻¹ * L) * (n * p⁻¹) * q) := by ring
        _ ≤ 9 * (1 / n ^ 2) := mul_le_mul_of_nonneg_left hprod_base (by positivity)
        _ = 9 / n ^ 2 := by ring
    have hsq : ((N : ℝ) * (4 * r + 1 : ℝ) * q) ^ 2 ≤ (9 / n ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbase 2
    have h_inv_n4 : 1 / n ^ 4 ≤ 1 / n := by
      rw [one_div_le_one_div (by positivity) hn_pos]
      have : n ^ 1 ≤ n ^ 4 := pow_le_pow_right₀ hn_ge1 (by omega)
      simpa using this
    calc (pollutedMeasure p q).real (failG1 n p)
        ≤ (N : ℝ) ^ 2 * (4 * r + 1 : ℝ) ^ 2 * q ^ 2 := h1
      _ = ((N : ℝ) * (4 * r + 1 : ℝ) * q) ^ 2 := by ring
      _ ≤ (9 / n ^ 2) ^ 2 := hsq
      _ = 81 * (1 / n ^ 4) := by ring
      _ ≤ 81 * (1 / n) := mul_le_mul_of_nonneg_left h_inv_n4 (by positivity)
      _ = 81 / n := by ring
  -- (3) Bound on failG2 \ failG5: ≤ 4 * Real.exp 1 / n
  have bG2 : (pollutedMeasure p q).real (failG2 n p \ failG5 n p) ≤ 4 * Real.exp 1 / n := by
    have h1 := prob_failG2_sdiff_failG5_le (n := n) hp0.le hq0 hpq
    have hpow_r : (1 - p) ^ r ≤ Real.exp 1 / L := by
      have hrp : n ≤ (r : ℝ) * p := (div_le_iff₀ hp0).mp hr_ge
      calc (1 - p) ^ r
          ≤ Real.exp (-(r : ℝ) * p) := one_sub_pow_le_exp_neg hp1 r
        _ ≤ Real.exp (-n) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ Real.exp 1 / L := hexp_neg_n
    have hN2q : (N : ℝ) ^ 2 * q ≤ L / n ^ 2 := by
      calc (N : ℝ) ^ 2 * q
          ≤ (n * p⁻¹ * L) ^ 2 * (p ^ 2 / (L * n ^ 4)) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hN_le 2) hq_ub' hq0 (by positivity)
        _ = L / n ^ 2 := by field_simp
    calc (pollutedMeasure p q).real (failG2 n p \ failG5 n p)
        ≤ 4 * ((N : ℝ) ^ 2 * q) * (1 - p) ^ r := by linarith
      _ ≤ 4 * (L / n ^ 2) * (Real.exp 1 / L) := by
          have hsub1 : ((N : ℝ) ^ 2 * q) * (1 - p) ^ r ≤ (L / n ^ 2) * (Real.exp 1 / L) :=
            mul_le_mul hN2q hpow_r (pow_nonneg (by linarith) r) (by positivity)
          linarith
      _ = 4 * Real.exp 1 * (1 / n ^ 2) := by field_simp
      _ ≤ 4 * Real.exp 1 * (1 / n) := mul_le_mul_of_nonneg_left h_inv_n2_le (by positivity)
      _ = 4 * Real.exp 1 / n := by ring
  -- (4) Bound on failG3: ≤ 6250 * Real.exp 1 / n
  have bG3 : (pollutedMeasure p q).real (failG3 n p) ≤ 6250 * Real.exp 1 / n := by
    have h1 := prob_failG3_le (n := n) hp0.le hq0 hpq
    have hL₃_ge : 3 * p⁻¹ * L - 1 ≤ (L₃ : ℝ) := by
      rw [hL₃_def, goodIntervalLen_def, ← hL_def]
      exact (Nat.sub_one_lt_floor _).le
    have hL₃p : 3 * L - 1 ≤ (L₃ : ℝ) * p := by
      have hp_mul : (3 * p⁻¹ * L - 1) * p ≤ (L₃ : ℝ) * p :=
        mul_le_mul_of_nonneg_right hL₃_ge hp0.le
      have heq : (3 * p⁻¹ * L - 1) * p = 3 * L - p := by field_simp
      linarith
    have hpow_L₃ : (1 - p) ^ L₃ ≤ Real.exp 1 * p ^ 3 := by
      have hexp3 : Real.exp (3 * L) = (Real.exp L) ^ 3 := by
        simpa using Real.exp_nat_mul L 3
      calc (1 - p) ^ L₃
          ≤ Real.exp (-(L₃ : ℝ) * p) := one_sub_pow_le_exp_neg hp1 L₃
        _ ≤ Real.exp (1 - 3 * L) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp 1 / Real.exp (3 * L) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, div_eq_mul_inv]
        _ = Real.exp 1 / (Real.exp L) ^ 3 := by rw [hexp3]
        _ = Real.exp 1 / (p⁻¹) ^ 3 := by rw [hL_def, Real.exp_log (inv_pos.mpr hp0)]
        _ = Real.exp 1 * p ^ 3 := by field_simp
    have hN2 : (N : ℝ) ^ 2 ≤ (n * p⁻¹ * L) ^ 2 := pow_le_pow_left₀ (by positivity) hN_le 2
    have h_pL5 : n ^ 3 * p * L ^ 2 ≤ 3125 := by
      have hn3L2 : n ^ 3 * L ^ 2 ≤ L ^ 5 := by
        have : n ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by positivity) hn_le_L 3
        calc n ^ 3 * L ^ 2 ≤ L ^ 3 * L ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
          _ = L ^ 5 := by ring
      calc n ^ 3 * p * L ^ 2 = p * (n ^ 3 * L ^ 2) := by ring
        _ ≤ p * L ^ 5 := mul_le_mul_of_nonneg_left hn3L2 hp0.le
        _ ≤ 3125 := mul_log_inv_pow_five_le hp0 hp1
    have hn2pL2 : n ^ 2 * p * L ^ 2 ≤ 3125 / n := by
      rw [le_div_iff₀ hn_pos]
      linarith [show n ^ 2 * p * L ^ 2 * n = n ^ 3 * p * L ^ 2 by ring]
    calc (pollutedMeasure p q).real (failG3 n p)
        ≤ 2 * (N : ℝ) ^ 2 * (1 - p) ^ L₃ := h1
      _ ≤ 2 * ((n * p⁻¹ * L) ^ 2 * (Real.exp 1 * p ^ 3)) := by
          have := mul_le_mul hN2 hpow_L₃ (pow_nonneg (by linarith) L₃) (by positivity)
          linarith
      _ = 2 * Real.exp 1 * (n ^ 2 * p * L ^ 2) := by field_simp
      _ ≤ 2 * Real.exp 1 * (3125 / n) :=
          mul_le_mul_of_nonneg_left hn2pL2 (by positivity)
      _ = 6250 * Real.exp 1 / n := by ring
  -- (5) Bound on failG4: ≤ 24 * Real.exp 1 / n
  have bG4 : (pollutedMeasure p q).real (failG4 n p) ≤ 24 * Real.exp 1 / n := by
    have h1 := prob_failG4_le (n := n) hn_pos.le hp0.le hq0 hpq
    set k := ⌊n / 4⌋₊ + 1
    have hk_gt : n / 4 < (k : ℝ) := by
      change n / 4 < ((⌊n / 4⌋₊ + 1 : ℕ) : ℝ)
      push_cast; exact Nat.lt_floor_add_one _
    have hk_pos : 0 < (k : ℝ) := by positivity
    have hWq : (2 * N * H₁ : ℝ) * q ≤ 2 / n := by
      calc (2 * N * H₁ : ℝ) * q
          ≤ (2 * (n * p⁻¹ * L) * (n ^ 2 * p⁻¹)) * (p ^ 2 / (L * n ^ 4)) := by
            refine mul_le_mul ?_ hq_ub' hq0 (by positivity)
            have := mul_le_mul hN_le hH₁_le (by positivity) (by positivity)
            linarith
        _ = 2 / n := by field_simp
    have hMcov : ((N / H₁ + 1 : ℕ) : ℝ) ≤ 3 * Real.exp (n + 1) := by
      have hdiv_nat : ((N / H₁ : ℕ) : ℝ) * (H₁ : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self N H₁
      have hdiv_le : ((N / H₁ : ℕ) : ℝ) ≤ 2 * L := by
        rw [← le_div_iff₀ hH₁_pos_real] at hdiv_nat
        calc ((N / H₁ : ℕ) : ℝ)
            ≤ (N : ℝ) / (H₁ : ℝ) := hdiv_nat
          _ ≤ (n * p⁻¹ * L) / ((1 / 2) * n ^ 2 * p⁻¹) :=
              div_le_div₀ (by positivity) hN_le (by positivity) hH₁_ge
          _ = 2 * L / n := by field_simp
          _ ≤ 2 * L / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hn_ge1
          _ = 2 * L := div_one _
      calc ((N / H₁ + 1 : ℕ) : ℝ)
          = ((N / H₁ : ℕ) : ℝ) + 1 := by push_cast; ring
        _ ≤ 2 * L + L := by linarith
        _ = 3 * L := by ring
        _ ≤ 3 * Real.exp (n + 1) := mul_le_mul_of_nonneg_left hL_le_exp (by positivity)
    have hexp_n1 : Real.exp (n + 1) ≤ Real.exp 1 * (Real.exp 4) ^ k := by
      calc Real.exp (n + 1)
          = Real.exp 1 * Real.exp n := by rw [add_comm, Real.exp_add]
        _ ≤ Real.exp 1 * Real.exp ((k : ℝ) * 4) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        _ = Real.exp 1 * (Real.exp 4) ^ k := by rw [Real.exp_nat_mul 4 k]
    have hratio_half : 2 * Real.exp 4 / n ≤ 1 / 2 := by
      rw [div_le_iff₀ hn_pos]; linarith
    have hpow_half : (1 / 2 : ℝ) ^ k ≤ 4 / n := by
      have h2k : (k : ℝ) ≤ (2 : ℝ) ^ k := le_two_pow_real k
      calc (1 / 2 : ℝ) ^ k
          = 1 / (2 : ℝ) ^ k := by rw [div_pow, one_pow]
        _ ≤ 1 / (k : ℝ) := one_div_le_one_div (by positivity) hk_pos |>.mpr h2k
        _ ≤ 1 / (n / 4) := one_div_le_one_div hk_pos (by positivity) |>.mpr hk_gt.le
        _ = 4 / n := by ring
    calc (pollutedMeasure p q).real (failG4 n p)
        ≤ 2 * ((N / H₁ + 1 : ℕ) : ℝ) * ((2 * N * H₁ : ℝ) * q) ^ k := h1
      _ ≤ 2 * (3 * Real.exp (n + 1)) * (2 / n) ^ k := by
          refine mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hWq k)
            (pow_nonneg (by positivity) k) (by positivity)
      _ ≤ 6 * (Real.exp 1 * (Real.exp 4) ^ k) * (2 / n) ^ k := by
          have := mul_le_mul_of_nonneg_right hexp_n1
            (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 / n) k)
          linarith
      _ = 6 * Real.exp 1 * ((Real.exp 4) ^ k * (2 / n) ^ k) := by ring
      _ = 6 * Real.exp 1 * (Real.exp 4 * (2 / n)) ^ k := by rw [← mul_pow]
      _ = 6 * Real.exp 1 * (2 * Real.exp 4 / n) ^ k := by ring_nf
      _ ≤ 6 * Real.exp 1 * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio_half k) (by positivity)
      _ ≤ 6 * Real.exp 1 * (4 / n) :=
          mul_le_mul_of_nonneg_left hpow_half (by positivity)
      _ = 24 * Real.exp 1 / n := by ring
  -- (6) Bound on failG6: ≤ 2 / n
  have bG6 : (pollutedMeasure p q).real (failG6 n p) ≤ 2 / n := by
    have h1 := prob_failG6_le (n := n) hp0.le hq0 hpq
    have h_pL : p * L ≤ 1 := mul_log_inv_le_one hp0 hp1
    have h_n5 : 1 / n ^ 5 ≤ 1 / n := by
      rw [one_div_le_one_div (by positivity) hn_pos]
      have : n ^ 1 ≤ n ^ 5 := pow_le_pow_right₀ hn_ge1 (by omega)
      simpa using this
    calc (pollutedMeasure p q).real (failG6 n p)
        ≤ 2 * (N : ℝ) ^ 3 * q ^ 2 := h1
      _ ≤ 2 * ((n * p⁻¹ * L) ^ 3 * (p ^ 2 / (L * n ^ 4)) ^ 2) := by
          have := mul_le_mul (pow_le_pow_left₀ (by positivity) hN_le 3)
            (pow_le_pow_left₀ hq0 hq_ub' 2) (sq_nonneg q) (by positivity)
          linarith
      _ = 2 * (p * L) * (1 / n ^ 5) := by field_simp
      _ ≤ 2 * 1 * (1 / n) := by
          have := mul_le_mul h_pL h_n5 (by positivity) (by positivity)
          linarith
      _ = 2 / n := by ring
  -- Combine all six bounds via union subadditivity and translation invariance
  rw [pollutedMeasure_real_not_isGoodBox, show {ξ | ¬ IsGoodBox n p (0, 0) ξ} =
      {ξ | ¬ IsGoodSquare n p 0 0 ξ} by ext ξ; simp [isGoodBox_iff]]
  set μ := pollutedMeasure p q
  have hu := measureReal_mono (μ := μ) (not_isGoodSquare_subset_failures n p) (measure_ne_top _ _)
  have u1 := measureReal_union_le (μ := μ)
    (failG5 n p ∪ failG1 n p ∪ (failG2 n p \ failG5 n p) ∪ failG3 n p ∪ failG4 n p) (failG6 n p)
  have u2 := measureReal_union_le (μ := μ)
    (failG5 n p ∪ failG1 n p ∪ (failG2 n p \ failG5 n p) ∪ failG3 n p) (failG4 n p)
  have u3 := measureReal_union_le (μ := μ)
    (failG5 n p ∪ failG1 n p ∪ (failG2 n p \ failG5 n p)) (failG3 n p)
  have u4 := measureReal_union_le (μ := μ)
    (failG5 n p ∪ failG1 n p) (failG2 n p \ failG5 n p)
  have u5 := measureReal_union_le (μ := μ) (failG5 n p) (failG1 n p)
  have hsum : μ.real {ξ | ¬ IsGoodSquare n p 0 0 ξ} ≤
      20 / n + 81 / n + 4 * Real.exp 1 / n + 6250 * Real.exp 1 / n +
        24 * Real.exp 1 / n + 2 / n := by
    linarith
  calc μ.real {ξ | ¬ IsGoodSquare n p 0 0 ξ}
      ≤ 20 / n + 81 / n + 4 * Real.exp 1 / n + 6250 * Real.exp 1 / n +
          24 * Real.exp 1 / n + 2 / n := hsum
    _ = (103 + 6278 * Real.exp 1) / n := by ring

/-- Uniform $(\varepsilon, p_0)$ upper bound on the failure probability of `IsGoodBox`
(`main.tex:697-757`, Lemma 3.3). -/
theorem prob_not_isGoodBox_le {ε : ℝ} (hε : 0 < ε) :
    ∃ p₀ > 0, ∀ p q : ℝ, 0 < p → p ≤ p₀ → 0 ≤ q → p + q ≤ 1 →
      q ≤ p ^ 2 / (Real.log (1 / p) * (goodParamN p) ^ 4) →
      ∀ z : ℤ × ℤ, (pollutedMeasure p q).real {ξ | ¬ IsGoodBox (goodParamN p) p z ξ} ≤ ε := by
  let C₀ : ℝ := 103 + 6278 * Real.exp 1
  have hC₀ : 0 < C₀ := by positivity
  let M : ℝ := max (max 16 (4 * Real.exp 4)) (C₀ / ε)
  have hM_pos : 0 < M :=
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _))
  let p₀ : ℝ := min (1 / 2) (Real.exp (Real.exp (M + 1)))⁻¹
  refine ⟨p₀, lt_min (by norm_num) (inv_pos.mpr (Real.exp_pos _)), ?_⟩
  intro p q hp0 hp_le hq0 hpq hq_ub z
  have hp_half : p ≤ 1 / 2 := hp_le.trans (min_le_left _ _)
  have hp_exp : p ≤ (Real.exp (Real.exp (M + 1)))⁻¹ := hp_le.trans (min_le_right _ _)
  have hpinv : Real.exp (Real.exp (M + 1)) ≤ p⁻¹ :=
    (le_inv_comm₀ (Real.exp_pos _) hp0).mpr hp_exp
  have hL : Real.exp (M + 1) ≤ Real.log p⁻¹ := by
    calc Real.exp (M + 1) = Real.log (Real.exp (Real.exp (M + 1))) := (Real.log_exp _).symm
      _ ≤ Real.log p⁻¹ := Real.log_le_log (Real.exp_pos _) hpinv
  have hlogL : M + 1 ≤ Real.log (Real.log p⁻¹) := by
    calc M + 1 = Real.log (Real.exp (M + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.log p⁻¹) := Real.log_le_log (Real.exp_pos _) hL
  have hM_le_n : M ≤ goodParamN p := by
    have hlt : Real.log (Real.log p⁻¹) < goodParamN p + 1 := by
      rw [goodParamN_def]; exact Nat.lt_floor_add_one _
    linarith
  have hn16 : 16 ≤ goodParamN p :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM_le_n
  have hn_exp : 4 * Real.exp 4 ≤ goodParamN p :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM_le_n
  have hn_C : C₀ / ε ≤ goodParamN p := le_trans (le_max_right _ _) hM_le_n
  have hn_pos : 0 < goodParamN p := lt_of_lt_of_le hM_pos hM_le_n
  have hdiv : C₀ / goodParamN p ≤ ε := by
    rw [div_le_iff₀ hn_pos]
    have := (div_le_iff₀ hε).mp hn_C
    linarith
  exact (prob_not_isGoodBox_le_div_goodParamN z hp0 hp_half hq0 hpq hn16 hn_exp hq_ub).trans hdiv

/-- Uniform $(\varepsilon, p_0)$ form of Lemma 3.3 (`main.tex:697-757`): for $n(p) =
\lfloor \log \log p^{-1} \rfloor$ and $q \le p^2 / (\log(1/p) \cdot n(p)^4)$, every box $B_z$ is
good with probability at least $1 - \varepsilon$ for all sufficiently small $p > 0$. -/
theorem prob_isGoodBox_ge_one_sub {ε : ℝ} (hε : 0 < ε) :
    ∃ p₀ > 0, ∀ p q : ℝ, 0 < p → p ≤ p₀ → 0 ≤ q → p + q ≤ 1 →
      q ≤ p ^ 2 / (Real.log (1 / p) * (goodParamN p) ^ 4) →
      ∀ z : ℤ × ℤ, 1 - ε ≤ (pollutedMeasure p q).real {ξ | IsGoodBox (goodParamN p) p z ξ} := by
  obtain ⟨p₀, hp₀, hbound⟩ := prob_not_isGoodBox_le hε
  refine ⟨p₀, hp₀, fun p q hp0 hp_le hq0 hpq hq_ub z ↦ ?_⟩
  have hc : (pollutedMeasure p q).real {ξ | ¬ IsGoodBox (goodParamN p) p z ξ} =
      1 - (pollutedMeasure p q).real {ξ | IsGoodBox (goodParamN p) p z ξ} :=
    probReal_compl_eq_one_sub (measurableSet_isGoodBox (goodParamN p) p z)
  linarith [hbound p q hp0 hp_le hq0 hpq hq_ub z]

/-- `Filter.Tendsto` form of the good-box failure bound as $p \to 0^+$ (`main.tex:697-757`). -/
theorem tendsto_prob_not_isGoodBox {q : ℝ → ℝ} (z : ℤ × ℤ)
    (hq0 : ∀ᶠ p in nhdsWithin 0 (Set.Ioi 0), 0 ≤ q p)
    (hpq : ∀ᶠ p in nhdsWithin 0 (Set.Ioi 0), p + q p ≤ 1)
    (hq : ∀ᶠ p in nhdsWithin 0 (Set.Ioi 0),
      q p ≤ p ^ 2 / (Real.log (1 / p) * (goodParamN p) ^ 4)) :
    Filter.Tendsto
      (fun p ↦ (pollutedMeasure p (q p)).real {ξ | ¬ IsGoodBox (goodParamN p) p z ξ})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨p₀, hp₀, hbound⟩ := prob_not_isGoodBox_le (half_pos hε)
  have hp_mem : ∀ᶠ p in nhdsWithin 0 (Set.Ioi 0), 0 < p ∧ p ≤ p₀ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hp₀)] with p hp1 hp2
    exact ⟨hp1, hp2⟩
  filter_upwards [hp_mem, hq0, hpq, hq] with p ⟨hp_pos, hp_le⟩ hq0_p hpq_p hq_p
  have hle := hbound p (q p) hp_pos hp_le hq0_p hpq_p hq_p z
  have hnn : 0 ≤ (pollutedMeasure p (q p)).real {ξ | ¬ IsGoodBox (goodParamN p) p z ξ} :=
    measureReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- **Lemma 3.3** (`main.tex:697-701`): for $n(p) = \lfloor \log \log
p^{-1} \rfloor$ and $q(p) \le p^2 / (\log(1/p) \cdot n(p)^4)$ eventually as $p \to 0^+$, the
probability $\mathbb{P}_{p,q(p)}(B_z \text{ is good})$ converges to $1$ as $p \to 0^+$. -/
theorem tendsto_prob_isGoodBox {q : ℝ → ℝ} (z : ℤ × ℤ)
    (hq0 : ∀ᶠ p in nhdsWithin 0 (Set.Ioi 0), 0 ≤ q p)
    (hpq : ∀ᶠ p in nhdsWithin 0 (Set.Ioi 0), p + q p ≤ 1)
    (hq : ∀ᶠ p in nhdsWithin 0 (Set.Ioi 0),
      q p ≤ p ^ 2 / (Real.log (1 / p) * (goodParamN p) ^ 4)) :
    Filter.Tendsto
      (fun p ↦ (pollutedMeasure p (q p)).real {ξ | IsGoodBox (goodParamN p) p z ξ})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_prob_not_isGoodBox z hq0 hpq hq)
  rw [sub_zero] at h1
  refine h1.congr fun p ↦ ?_
  have hc : (pollutedMeasure p (q p)).real {ξ | ¬ IsGoodBox (goodParamN p) p z ξ} =
      1 - (pollutedMeasure p (q p)).real {ξ | IsGoodBox (goodParamN p) p z ξ} :=
    probReal_compl_eq_one_sub (measurableSet_isGoodBox (goodParamN p) p z)
  change 1 - (pollutedMeasure p (q p)).real {ξ | ¬ IsGoodBox (goodParamN p) p z ξ} = _
  linarith

end Papers.arxiv_2503_15746
