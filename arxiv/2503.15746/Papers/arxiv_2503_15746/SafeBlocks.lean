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
# Polluted Modified Bootstrap Percolation: Block Dimensions, Safe Blocks, and Lemma 2.1

This module formalizes the Section 2 safe-block setup (`main.tex:278-385`) of Gravner, Holroyd,
Lee, and Sivakoff:
- Block dimensions (`blockWidth`, `blockHeight`, `vertProtHeight`, `horizProtWidth`), half-blocks,
  protective rectangles (`vertProtRect`, `horizProtRect`, `protectiveRegion`, `safeCore`), and
  safe-block predicates (`IsSafeBlockWith`, `IsSafeBlock`, `(S1)`–`(S3)`).
- Coordinate footprints (`safeBlockFootprint`), disjointness under lattice separation, lattice
  reflection/rotation symmetries (`negSndCfg`, `negFstCfg`, `negFstNegSndCfg`), measure-preserving
  invariance of `pollutedMeasure`, and `mbpVertAugStep` symmetry lemmas.
- **Lemma 2.1** (`prob_isSafeBlock_ge`): high-probability existence of
  safe blocks in the upper-bound regime $q \ge C p^2 / \log(1 / p)$.
-/

public section

namespace Papers.arxiv_2503_15746

open MeasureTheory ProbabilityTheory Combinatorics.Grid

/-! ### Section 2 block dimensions, safe blocks, footprints, and reflection symmetries -/

/-- Block width $M = \lfloor \delta p^{-1} \log p^{-1} \rfloor$ (`main.tex:280`). -/
noncomputable def blockWidth (δ p : ℝ) : ℕ :=
  ⌊δ * p⁻¹ * Real.log p⁻¹⌋₊

lemma blockWidth_def (δ p : ℝ) : blockWidth δ p = ⌊δ * p⁻¹ * Real.log p⁻¹⌋₊ := by rfl

/-- Block height $N = 2 m \lceil \varepsilon / (m p) \rceil$ (`main.tex:281`). -/
noncomputable def blockHeight (m : ℕ) (ε p : ℝ) : ℕ :=
  2 * m * ⌈ε / ((m : ℝ) * p)⌉₊

lemma blockHeight_def (m : ℕ) (ε p : ℝ) :
    blockHeight m ε p = 2 * m * ⌈ε / ((m : ℝ) * p)⌉₊ := by rfl

@[simp] lemma blockHeight_div_two (m : ℕ) (ε p : ℝ) :
    blockHeight m ε p / 2 = m * ⌈ε / ((m : ℝ) * p)⌉₊ := by
  rw [blockHeight_def, mul_assoc]
  exact Nat.mul_div_right _ (by omega)

lemma two_mul_blockHeight_div_two (m : ℕ) (ε p : ℝ) :
    2 * (blockHeight m ε p / 2) = blockHeight m ε p := by
  rw [blockHeight_div_two, blockHeight_def, mul_assoc]

/-- Vertical protective height $H_V = k \lceil \varepsilon p^{-1} \rceil$ (`main.tex:296`). -/
noncomputable def vertProtHeight (k : ℕ) (ε p : ℝ) : ℕ :=
  k * ⌈ε * p⁻¹⌉₊

lemma vertProtHeight_def (k : ℕ) (ε p : ℝ) : vertProtHeight k ε p = k * ⌈ε * p⁻¹⌉₊ := by rfl

/-- Horizontal protective width $W_H = k \lfloor \delta p^{-1} \log p^{-1} \rfloor$
(`main.tex:297`). -/
noncomputable def horizProtWidth (k : ℕ) (δ p : ℝ) : ℕ :=
  k * blockWidth δ p

lemma horizProtWidth_def (k : ℕ) (δ p : ℝ) : horizProtWidth k δ p = k * blockWidth δ p := by rfl

/-- Lattice block $R_z = (M z_1, N z_2) + ([0, M - 1] \times [0, N - 1])$ (`main.tex:285`). -/
noncomputable def blockRect (m : ℕ) (ε δ p : ℝ) (z : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  rectFinset ((blockWidth δ p : ℤ) * z.1) ((blockHeight m ε p : ℤ) * z.2)
    (blockWidth δ p) (blockHeight m ε p)

lemma blockRect_def (m : ℕ) (ε δ p : ℝ) (z : ℤ × ℤ) :
    blockRect m ε δ p z =
      rectFinset ((blockWidth δ p : ℤ) * z.1) ((blockHeight m ε p : ℤ) * z.2)
        (blockWidth δ p) (blockHeight m ε p) := by rfl

/-- Bottom half of $R_z$, of height $N / 2$ (`main.tex:297`). -/
noncomputable def blockBottomHalf (m : ℕ) (ε δ p : ℝ) (z : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  rectFinset ((blockWidth δ p : ℤ) * z.1) ((blockHeight m ε p : ℤ) * z.2)
    (blockWidth δ p) (blockHeight m ε p / 2)

lemma blockBottomHalf_def (m : ℕ) (ε δ p : ℝ) (z : ℤ × ℤ) :
    blockBottomHalf m ε δ p z =
      rectFinset ((blockWidth δ p : ℤ) * z.1) ((blockHeight m ε p : ℤ) * z.2)
        (blockWidth δ p) (blockHeight m ε p / 2) := by rfl

/-- Upper half of $R_z$, of height $N / 2$ (`main.tex:293`). -/
noncomputable def blockUpperHalf (m : ℕ) (ε δ p : ℝ) (z : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  rectFinset ((blockWidth δ p : ℤ) * z.1)
    ((blockHeight m ε p : ℤ) * z.2 + (blockHeight m ε p / 2 : ℕ))
    (blockWidth δ p) (blockHeight m ε p / 2)

lemma blockUpperHalf_def (m : ℕ) (ε δ p : ℝ) (z : ℤ × ℤ) :
    blockUpperHalf m ε δ p z =
      rectFinset ((blockWidth δ p : ℤ) * z.1)
        ((blockHeight m ε p : ℤ) * z.2 + (blockHeight m ε p / 2 : ℕ))
        (blockWidth δ p) (blockHeight m ε p / 2) := by rfl

/-- Vertical protective rectangle of width $m$ and height $k \lceil \varepsilon p^{-1} \rceil$
centered horizontally at $x_1$ with top edge aligned to the top of $R_z$ (`main.tex:296`). -/
noncomputable def vertProtRect (m k : ℕ) (ε p : ℝ) (z x : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  rectFinset (x.1 - (m / 2 : ℕ))
    ((blockHeight m ε p : ℤ) * z.2 + (blockHeight m ε p : ℤ) - (vertProtHeight k ε p : ℤ))
    m (vertProtHeight k ε p)

lemma vertProtRect_def (m k : ℕ) (ε p : ℝ) (z x : ℤ × ℤ) :
    vertProtRect m k ε p z x =
      rectFinset (x.1 - (m / 2 : ℕ))
        ((blockHeight m ε p : ℤ) * z.2 + (blockHeight m ε p : ℤ) - (vertProtHeight k ε p : ℤ))
        m (vertProtHeight k ε p) := by rfl

/-- Horizontal protective rectangle of width $k \lfloor \delta p^{-1} \log p^{-1} \rfloor$ and
height $m$ starting at the left edge of $R_z$ at height $y_H$ (`main.tex:297`). -/
noncomputable def horizProtRect (m k : ℕ) (δ p : ℝ) (z : ℤ × ℤ) (y_H : ℤ) : Finset (ℤ × ℤ) :=
  rectFinset ((blockWidth δ p : ℤ) * z.1) y_H (horizProtWidth k δ p) m

lemma horizProtRect_def (m k : ℕ) (δ p : ℝ) (z : ℤ × ℤ) (y_H : ℤ) :
    horizProtRect m k δ p z y_H =
      rectFinset ((blockWidth δ p : ℤ) * z.1) y_H (horizProtWidth k δ p) m := by rfl

/-- Protective region of a safe block $R_z$ with witness $(x, y_H)$, defined as the union of the
vertical and horizontal protective rectangles (`main.tex:345`). -/
noncomputable def protectiveRegion (m k : ℕ) (ε δ p : ℝ) (z x : ℤ × ℤ) (y_H : ℤ) :
    Finset (ℤ × ℤ) :=
  vertProtRect m k ε p z x ∪ horizProtRect m k δ p z y_H

lemma protectiveRegion_def (m k : ℕ) (ε δ p : ℝ) (z x : ℤ × ℤ) (y_H : ℤ) :
    protectiveRegion m k ε δ p z x y_H =
      vertProtRect m k ε p z x ∪ horizProtRect m k δ p z y_H := by rfl

/-- Safe-block core consisting of the middle vertical line segment of `vertProtRect` and the middle
horizontal line segment of `horizProtRect` (`main.tex:345-346`). -/
noncomputable def safeCore (m k : ℕ) (ε δ p : ℝ) (z x : ℤ × ℤ) (y_H : ℤ) : Finset (ℤ × ℤ) :=
  rectFinset x.1
    ((blockHeight m ε p : ℤ) * z.2 + (blockHeight m ε p : ℤ) - (vertProtHeight k ε p : ℤ))
    1 (vertProtHeight k ε p) ∪
  rectFinset ((blockWidth δ p : ℤ) * z.1) (y_H + (m / 2 : ℕ)) (horizProtWidth k δ p) 1

lemma safeCore_def (m k : ℕ) (ε δ p : ℝ) (z x : ℤ × ℤ) (y_H : ℤ) :
    safeCore m k ε δ p z x y_H =
      rectFinset x.1
        ((blockHeight m ε p : ℤ) * z.2 + (blockHeight m ε p : ℤ) - (vertProtHeight k ε p : ℤ))
        1 (vertProtHeight k ε p) ∪
      rectFinset ((blockWidth δ p : ℤ) * z.1) (y_H + (m / 2 : ℕ)) (horizProtWidth k δ p) 1 := by
  rfl

/-- Conditions `(S1)`–`(S3)` (`main.tex:293-298`) for block $R_z$ witnessed by closed site $x$ in
its upper half and horizontal strip base height $y_H$ in its bottom half. -/
structure IsSafeBlockWith (m k : ℕ) (ε δ p : ℝ) (z x : ℤ × ℤ) (y_H : ℤ)
    (ξ : (ℤ × ℤ) → SiteState) : Prop where
  /-- $x$ lies in the upper half of $R_z$. -/
  mem_upper : x ∈ blockUpperHalf m ε δ p z
  /-- `(S1)` $x$ is closed. -/
  s1 : ξ x = .closed
  /-- `(S2)` Non-empty $m \times H_V$ vertical rectangle with top edge inside the top edge of
  $R_z$, containing $x$ on its middle vertical line, with no initially occupied sites. -/
  s2_pos : 1 ≤ m ∧ 1 ≤ vertProtHeight k ε p
  s2_horiz : (blockWidth δ p : ℤ) * z.1 ≤ x.1 - (m / 2 : ℕ) ∧
    x.1 - (m / 2 : ℕ) + (m : ℤ) ≤ (blockWidth δ p : ℤ) * z.1 + (blockWidth δ p : ℤ)
  s2_vert :
    (blockHeight m ε p : ℤ) * z.2 + (blockHeight m ε p : ℤ) - (vertProtHeight k ε p : ℤ) ≤ x.2
  s2_unocc : ∀ u ∈ vertProtRect m k ε p z x, ξ u ≠ .occupied
  /-- `(S3)` Non-empty $W_H \times m$ horizontal rectangle with left edge inside the bottom half
  of the left edge of $R_z$, with no initially occupied sites. -/
  s3_pos : 1 ≤ horizProtWidth k δ p
  s3_vert : (blockHeight m ε p : ℤ) * z.2 ≤ y_H ∧
    y_H + (m : ℤ) ≤ (blockHeight m ε p : ℤ) * z.2 + (blockHeight m ε p / 2 : ℕ)
  s3_unocc : ∀ u ∈ horizProtRect m k δ p z y_H, ξ u ≠ .occupied

/-- Whether block $R_z$ is safe (`main.tex:293-298`). -/
def IsSafeBlock (m k : ℕ) (ε δ p : ℝ) (z : ℤ × ℤ) (ξ : (ℤ × ℤ) → SiteState) : Prop :=
  ∃ x : ℤ × ℤ, ∃ y_H : ℤ, IsSafeBlockWith m k ε δ p z x y_H ξ

lemma isSafeBlock_iff {m k : ℕ} {ε δ p : ℝ} {z : ℤ × ℤ} {ξ : (ℤ × ℤ) → SiteState} :
    IsSafeBlock m k ε δ p z ξ ↔
      ∃ x : ℤ × ℤ, ∃ y_H : ℤ, IsSafeBlockWith m k ε δ p z x y_H ξ := by rfl

/-- Rectangular coordinate footprint containing $R_z$ and every candidate protective region of
$R_z$ (`main.tex:505-506`). -/
noncomputable def safeBlockFootprint (m k : ℕ) (ε δ p : ℝ) (z : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  let M := blockWidth δ p
  let N := blockHeight m ε p
  let H_V := vertProtHeight k ε p
  let W_H := horizProtWidth k δ p
  rectFinset ((M : ℤ) * z.1) ((N : ℤ) * z.2 + (N : ℤ) - (max N H_V : ℤ))
    (max M W_H) (max N H_V)

lemma safeBlockFootprint_def (m k : ℕ) (ε δ p : ℝ) (z : ℤ × ℤ) :
    safeBlockFootprint m k ε δ p z =
      rectFinset ((blockWidth δ p : ℤ) * z.1)
        ((blockHeight m ε p : ℤ) * z.2 + (blockHeight m ε p : ℤ) -
          (max (blockHeight m ε p) (vertProtHeight k ε p) : ℤ))
        (max (blockWidth δ p) (horizProtWidth k δ p))
        (max (blockHeight m ε p) (vertProtHeight k ε p)) := by rfl

lemma safeCore_subset_protectiveRegion {m k : ℕ} {ε δ p : ℝ} {z x : ℤ × ℤ} {y_H : ℤ}
    (hm : 1 ≤ m) :
    safeCore m k ε δ p z x y_H ⊆ protectiveRegion m k ε δ p z x y_H := by
  intro u hu
  rw [safeCore_def, Finset.mem_union] at hu
  rw [protectiveRegion_def, vertProtRect_def, horizProtRect_def, Finset.mem_union]
  rcases hu with hu | hu
  · left
    rw [mem_rectFinset_iff] at hu ⊢
    omega
  · right
    rw [mem_rectFinset_iff] at hu ⊢
    omega

lemma isSafeBlockWith_congr {m k : ℕ} {ε δ p : ℝ} {z x : ℤ × ℤ} {y_H : ℤ}
    {ξ₁ ξ₂ : (ℤ × ℤ) → SiteState}
    (h : ∀ u ∈ safeBlockFootprint m k ε δ p z, ξ₁ u = ξ₂ u) :
    IsSafeBlockWith m k ε δ p z x y_H ξ₁ ↔ IsSafeBlockWith m k ε δ p z x y_H ξ₂ := by
  have hN2 : 2 * (blockHeight m ε p / 2) = blockHeight m ε p := two_mul_blockHeight_div_two m ε p
  have hmem_x (hx : x ∈ blockUpperHalf m ε δ p z) : x ∈ safeBlockFootprint m k ε δ p z := by
    rw [blockUpperHalf_def, mem_rectFinset_iff] at hx
    rw [safeBlockFootprint_def, mem_rectFinset_iff]
    refine ⟨⟨hx.1.1, lt_of_lt_of_le hx.1.2 (by simp)⟩, ⟨?_, ?_⟩⟩ <;> omega
  have hmem_V (hs2h : (blockWidth δ p : ℤ) * z.1 ≤ x.1 - (m / 2 : ℕ) ∧
      x.1 - (m / 2 : ℕ) + (m : ℤ) ≤ (blockWidth δ p : ℤ) * z.1 + (blockWidth δ p : ℤ))
      {u : ℤ × ℤ} (hu : u ∈ vertProtRect m k ε p z x) :
      u ∈ safeBlockFootprint m k ε δ p z := by
    rw [vertProtRect_def, mem_rectFinset_iff] at hu
    rw [safeBlockFootprint_def, mem_rectFinset_iff]
    refine ⟨⟨by omega, ?_⟩, ⟨?_, ?_⟩⟩
    · have : u.1 < (blockWidth δ p : ℤ) * z.1 + (blockWidth δ p : ℤ) := by omega
      exact lt_of_lt_of_le this (by simp)
    · have : (vertProtHeight k ε p : ℤ) ≤ max (blockHeight m ε p) (vertProtHeight k ε p) := by simp
      omega
    · omega
  have hmem_W (hs3v : (blockHeight m ε p : ℤ) * z.2 ≤ y_H ∧
      y_H + (m : ℤ) ≤ (blockHeight m ε p : ℤ) * z.2 + (blockHeight m ε p / 2 : ℕ))
      {u : ℤ × ℤ} (hu : u ∈ horizProtRect m k δ p z y_H) :
      u ∈ safeBlockFootprint m k ε δ p z := by
    rw [horizProtRect_def, mem_rectFinset_iff] at hu
    rw [safeBlockFootprint_def, mem_rectFinset_iff]
    refine ⟨⟨hu.1.1, lt_of_lt_of_le hu.1.2 (by simp)⟩, ⟨?_, ?_⟩⟩
    · have : (blockHeight m ε p : ℤ) ≤ max (blockHeight m ε p) (vertProtHeight k ε p) := by simp
      omega
    · omega
  constructor
  · rintro ⟨hx, hs1, hs2p, hs2h, hs2v, hs2u, hs3p, hs3v, hs3u⟩
    exact ⟨hx, h x (hmem_x hx) ▸ hs1, hs2p, hs2h, hs2v,
      fun u hu ↦ h u (hmem_V hs2h hu) ▸ hs2u u hu, hs3p, hs3v,
      fun u hu ↦ h u (hmem_W hs3v hu) ▸ hs3u u hu⟩
  · rintro ⟨hx, hs1, hs2p, hs2h, hs2v, hs2u, hs3p, hs3v, hs3u⟩
    exact ⟨hx, (h x (hmem_x hx)).trans hs1, hs2p, hs2h, hs2v,
      fun u hu ↦ (h u (hmem_V hs2h hu)).symm ▸ hs2u u hu, hs3p, hs3v,
      fun u hu ↦ (h u (hmem_W hs3v hu)).symm ▸ hs3u u hu⟩

lemma isSafeBlock_congr {m k : ℕ} {ε δ p : ℝ} {z : ℤ × ℤ} {ξ₁ ξ₂ : (ℤ × ℤ) → SiteState}
    (h : ∀ u ∈ safeBlockFootprint m k ε δ p z, ξ₁ u = ξ₂ u) :
    IsSafeBlock m k ε δ p z ξ₁ ↔ IsSafeBlock m k ε δ p z ξ₂ :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ isSafeBlockWith_congr h

/-- `{ξ | IsSafeBlock m k ε δ p z ξ}` is measurable with respect to the coordinate $\sigma$-algebra
on `safeBlockFootprint m k ε δ p z`. -/
lemma measurableSet_blockSigma_isSafeBlock (m k : ℕ) (ε δ p : ℝ) (z : ℤ × ℤ) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (safeBlockFootprint m k ε δ p z : Set (ℤ × ℤ))]
      {ξ | IsSafeBlock m k ε δ p z ξ} := by
  classical
  let B := safeBlockFootprint m k ε δ p z
  let res : ((ℤ × ℤ) → SiteState) → (B → SiteState) := fun ξ u ↦ ξ u.1
  let extCfg : (B → SiteState) → ((ℤ × ℤ) → SiteState) :=
    fun σ u ↦ if hu : u ∈ B then σ ⟨u, hu⟩ else .openSite
  have hres : Measurable[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (B : Set (ℤ × ℤ))] res :=
    @Measurable.of_eval _ _ _
      (TauCeti.Probability.blockSigma (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (B : Set (ℤ × ℤ)))
      _ res fun (u : B) ↦
        TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) u.2
  have heq : {ξ | IsSafeBlock m k ε δ p z ξ} =
      res ⁻¹' {σ : B → SiteState | IsSafeBlock m k ε δ p z (extCfg σ)} := by
    ext ξ
    refine isSafeBlock_congr fun u hu ↦ ?_
    have huB : u ∈ B := hu
    simp [res, extCfg, huB]
  rw [heq]
  have htop : @MeasurableSet (B → SiteState) inferInstance
      {σ | IsSafeBlock m k ε δ p z (extCfg σ)} :=
    DiscreteMeasurableSpace.forall_measurableSet _
  exact htop.preimage hres

lemma measurableSet_isSafeBlock (m k : ℕ) (ε δ p : ℝ) (z : ℤ × ℤ) :
    MeasurableSet {ξ : (ℤ × ℤ) → SiteState | IsSafeBlock m k ε δ p z ξ} :=
  TauCeti.Probability.blockSigma_le _ (fun i _ ↦ measurable_pi_apply i) _
    (measurableSet_blockSigma_isSafeBlock m k ε δ p z)

/-- Disjointness of `safeBlockFootprint` when two block indices are separated horizontally by at
least $\max(k, 1)$ or vertically by at least $K_y$ (where $\max(N, H_V) \le K_y N$). -/
lemma disjoint_safeBlockFootprint {m k K_y : ℕ} {ε δ p : ℝ} {z₁ z₂ : ℤ × ℤ}
    (hHV : max (blockHeight m ε p) (vertProtHeight k ε p) ≤ K_y * blockHeight m ε p)
    (hsep : max k 1 ≤ (z₁.1 - z₂.1).natAbs ∨ K_y ≤ (z₁.2 - z₂.2).natAbs) :
    Disjoint (safeBlockFootprint m k ε δ p z₁) (safeBlockFootprint m k ε δ p z₂) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rw [safeBlockFootprint_def, horizProtWidth_def, mem_rectFinset_iff] at hu₁ hu₂
  set M := blockWidth δ p
  set N := blockHeight m ε p
  set H := max N (vertProtHeight k ε p)
  rcases hsep with hx | hy
  · have hW : max M (k * M) ≤ max k 1 * M := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · have : max k 1 = k := max_eq_left hkpos
        rw [this, max_eq_right (Nat.le_mul_of_pos_left M hkpos)]
    have hW' : ((max M (k * M) : ℕ) : ℤ) ≤ ((max k 1 : ℕ) : ℤ) * (M : ℤ) := by
      exact Nat.cast_le.mpr hW
    by_cases hle : z₁.1 ≤ z₂.1
    · have hdiff : ((max k 1 : ℕ) : ℤ) ≤ z₂.1 - z₁.1 := by omega
      have hmul : ((max k 1 : ℕ) : ℤ) * (M : ℤ) ≤ (z₂.1 - z₁.1) * (M : ℤ) :=
        mul_le_mul_of_nonneg_right hdiff (Nat.cast_nonneg M)
      nlinarith [hu₁.1.2, hu₂.1.1]
    · have hdiff : ((max k 1 : ℕ) : ℤ) ≤ z₁.1 - z₂.1 := by omega
      have hmul : ((max k 1 : ℕ) : ℤ) * (M : ℤ) ≤ (z₁.1 - z₂.1) * (M : ℤ) :=
        mul_le_mul_of_nonneg_right hdiff (Nat.cast_nonneg M)
      nlinarith [hu₂.1.2, hu₁.1.1]
  · have hH' : (H : ℤ) ≤ (K_y : ℤ) * (N : ℤ) := Nat.cast_le.mpr hHV
    have hmax_eq : max (N : ℤ) (vertProtHeight k ε p : ℤ) = (H : ℤ) :=
      (Nat.cast_max N (vertProtHeight k ε p)).symm
    by_cases hle : z₁.2 ≤ z₂.2
    · have hdiff : (K_y : ℤ) ≤ z₂.2 - z₁.2 := by omega
      have hmul : (K_y : ℤ) * (N : ℤ) ≤ (z₂.2 - z₁.2) * (N : ℤ) :=
        mul_le_mul_of_nonneg_right hdiff (Nat.cast_nonneg N)
      nlinarith [hu₁.2.2, hu₂.2.1, hmax_eq]
    · have hdiff : (K_y : ℤ) ≤ z₁.2 - z₂.2 := by omega
      have hmul : (K_y : ℤ) * (N : ℤ) ≤ (z₁.2 - z₂.2) * (N : ℤ) :=
        mul_le_mul_of_nonneg_right hdiff (Nat.cast_nonneg N)
      nlinarith [hu₂.2.2, hu₁.2.1, hmax_eq]

/-- Vertical reflection `(x, y) ↦ (x, -y)` on configurations (`UpperBound` bottom corridor). -/
def negSndCfg (ξ : (ℤ × ℤ) → SiteState) : (ℤ × ℤ) → SiteState :=
  fun u ↦ ξ (u.1, -u.2)

/-- Horizontal reflection `(x, y) ↦ (-x, y)` on configurations (`UpperBound` left corridor). -/
def negFstCfg (ξ : (ℤ × ℤ) → SiteState) : (ℤ × ℤ) → SiteState :=
  fun u ↦ ξ (-u.1, u.2)

@[simp] lemma negSndCfg_apply (ξ : (ℤ × ℤ) → SiteState) (u : ℤ × ℤ) :
    negSndCfg ξ u = ξ (u.1, -u.2) := by rfl

@[simp] lemma negFstCfg_apply (ξ : (ℤ × ℤ) → SiteState) (u : ℤ × ℤ) :
    negFstCfg ξ u = ξ (-u.1, u.2) := by rfl

@[simp] lemma negSndCfg_involutive (ξ : (ℤ × ℤ) → SiteState) :
    negSndCfg (negSndCfg ξ) = ξ := by ext ⟨x, y⟩; simp

@[simp] lemma negFstCfg_involutive (ξ : (ℤ × ℤ) → SiteState) :
    negFstCfg (negFstCfg ξ) = ξ := by ext ⟨x, y⟩; simp

private lemma mbpVertAugStep_congr_of {ξ₁ ξ₂ : (ℤ × ℤ) → SiteState} {u v : ℤ × ℤ}
    (hx : ξ₁ u = ξ₂ v)
    (hH : hasHorizOccupied ξ₁ u ↔ hasHorizOccupied ξ₂ v)
    (hV : hasVertOccupied ξ₁ u ↔ hasVertOccupied ξ₂ v)
    (hBV : hasBothVertOccupied ξ₁ u ↔ hasBothVertOccupied ξ₂ v) :
    mbpVertAugStep ξ₁ u = mbpVertAugStep ξ₂ v := by
  have hc : mbpVertAugStep ξ₁ u = .closed ↔ mbpVertAugStep ξ₂ v = .closed := by
    simp only [mbpVertAugStep_eq_closed_iff, hx]
  have ho : mbpVertAugStep ξ₁ u = .occupied ↔ mbpVertAugStep ξ₂ v = .occupied := by
    simp only [mbpVertAugStep_eq_occupied_iff, hx, hH, hV, hBV]
  rcases h1 : mbpVertAugStep ξ₁ u with _ | _ | _ <;>
    rcases h2 : mbpVertAugStep ξ₂ v with _ | _ | _ <;> simp_all

lemma mbpVertAugStep_comp_negSnd (ξ : (ℤ × ℤ) → SiteState) :
    mbpVertAugStep (negSndCfg ξ) = negSndCfg (mbpVertAugStep ξ) := by
  ext ⟨x, y⟩
  have h1 : -(y - 1) = -y + 1 := by omega
  have h2 : -(y + 1) = -y - 1 := by omega
  exact mbpVertAugStep_congr_of rfl (by simp) (by simp [h1, h2, or_comm])
    (by simp [h1, h2, and_comm])

lemma mbpVertAugStep_comp_negFst (ξ : (ℤ × ℤ) → SiteState) :
    mbpVertAugStep (negFstCfg ξ) = negFstCfg (mbpVertAugStep ξ) := by
  ext ⟨x, y⟩
  have h1 : -(x - 1) = -x + 1 := by omega
  have h2 : -(x + 1) = -x - 1 := by omega
  exact mbpVertAugStep_congr_of rfl (by simp [h1, h2, or_comm]) (by simp) (by simp)

/-- Invariance of `pollutedMeasure p q` under any lattice bijection $e : \mathbb{Z}^2 \simeq
\mathbb{Z}^2$. -/
lemma pollutedMeasure_map_equiv (p q : ℝ) (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) :
    (pollutedMeasure p q).map (fun ξ u ↦ ξ (e u)) = pollutedMeasure p q := by
  rw [pollutedMeasure_def]
  set P := Measure.infinitePi fun _ : ℤ × ℤ ↦ pollutedSiteMeasure p q
  have hind0 := TauCeti.Probability.iIndepFun_eval_infinitePi
    (fun _ : ℤ × ℤ ↦ pollutedSiteMeasure p q)
  have hind : iIndepFun (fun u (ξ : (ℤ × ℤ) → SiteState) ↦ ξ (e u)) P := by
    rw [iIndepFun_iff] at hind0 ⊢
    intro s f' hf'
    have hs := hind0 (s.map e.toEmbedding)
      (f' := fun j ↦ f' (e.symm j))
      (fun j hj ↦ by
        rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
        simpa using hf' i hi)
    have hInter : (⋂ j ∈ s.map e.toEmbedding, f' (e.symm j)) = ⋂ i ∈ s, f' i := by
      ext ξ
      simp only [Set.mem_iInter, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro h i hi; simpa using h (e i) ⟨i, hi, rfl⟩
      · rintro h _ ⟨i, hi, rfl⟩; simpa using h i hi
    have hProd : (∏ j ∈ s.map e.toEmbedding, P (f' (e.symm j))) = ∏ i ∈ s, P (f' i) := by
      simp
    rwa [hInter, hProd] at hs
  rw [hind.map_fun_eq_infinitePi_map (fun u ↦ measurable_pi_apply (e u))]
  congr 1; funext u
  exact Measure.infinitePi_map_eval (μ := fun _ : ℤ × ℤ ↦ pollutedSiteMeasure p q) (e u)

/-- Reflected coordinate footprint of `IsSafeBlock m k ε δ p z (negSndCfg ξ)`. -/
noncomputable def safeBlockFootprintNegSnd (m k : ℕ) (ε δ p : ℝ) (z : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (safeBlockFootprint m k ε δ p z).image fun u ↦ (u.1, -u.2)

lemma measurableSet_blockSigma_isSafeBlock_negSnd (m k : ℕ) (ε δ p : ℝ) (z : ℤ × ℤ) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i)
      (safeBlockFootprintNegSnd m k ε δ p z : Set (ℤ × ℤ))]
      {ξ | IsSafeBlock m k ε δ p z (negSndCfg ξ)} := by
  have hmeas : Measurable[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i)
      (safeBlockFootprintNegSnd m k ε δ p z : Set (ℤ × ℤ)),
      TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i)
      (safeBlockFootprint m k ε δ p z : Set (ℤ × ℤ))] negSndCfg := by
    rw [TauCeti.Probability.blockSigma_eq_comap_restrict
        (Z := fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i)
        (S := (safeBlockFootprint m k ε δ p z : Set (ℤ × ℤ))),
      measurable_comap_iff]
    refine @Measurable.of_eval _ _ _
      (TauCeti.Probability.blockSigma (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i)
        (safeBlockFootprintNegSnd m k ε δ p z : Set (ℤ × ℤ))) _ _ fun u ↦ ?_
    have hu : (u.1.1, -u.1.2) ∈ (safeBlockFootprintNegSnd m k ε δ p z : Set (ℤ × ℤ)) := by
      simp only [safeBlockFootprintNegSnd, Finset.mem_coe, Finset.mem_image]
      exact ⟨u.1, u.2, rfl⟩
    exact TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) hu
  exact (measurableSet_blockSigma_isSafeBlock m k ε δ p z).preimage hmeas

lemma pollutedMeasure_real_isSafeBlock_negSnd (m k : ℕ) (ε δ p q : ℝ) (z : ℤ × ℤ) :
    (pollutedMeasure p q).real {ξ | IsSafeBlock m k ε δ p z (negSndCfg ξ)} =
      (pollutedMeasure p q).real {ξ | IsSafeBlock m k ε δ p z ξ} := by
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    { toFun := fun u ↦ (u.1, -u.2)
      invFun := fun u ↦ (u.1, -u.2)
      left_inv := fun ⟨x, y⟩ ↦ by simp
      right_inv := fun ⟨x, y⟩ ↦ by simp }
  have hmap := pollutedMeasure_map_equiv p q e
  have hm : Measurable (fun ξ u ↦ ξ (e u) : ((ℤ × ℤ) → SiteState) → (ℤ × ℤ) → SiteState) :=
    Measurable.of_eval fun u ↦ measurable_pi_apply (e u)
  have hset : ((fun ξ u ↦ ξ (e u)) ⁻¹' {ξ | IsSafeBlock m k ε δ p z ξ}) =
      {ξ | IsSafeBlock m k ε δ p z (negSndCfg ξ)} := by
    ext ξ; rfl
  rw [← hset, ← map_measureReal_apply hm (measurableSet_isSafeBlock m k ε δ p z), hmap]

lemma pollutedMeasure_real_isSafeBlock_negFst (m k : ℕ) (ε δ p q : ℝ) (z : ℤ × ℤ) :
    (pollutedMeasure p q).real {ξ | IsSafeBlock m k ε δ p z (negFstCfg ξ)} =
      (pollutedMeasure p q).real {ξ | IsSafeBlock m k ε δ p z ξ} := by
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    { toFun := fun u ↦ (-u.1, u.2)
      invFun := fun u ↦ (-u.1, u.2)
      left_inv := fun ⟨x, y⟩ ↦ by simp
      right_inv := fun ⟨x, y⟩ ↦ by simp }
  have hmap := pollutedMeasure_map_equiv p q e
  have hm : Measurable (fun ξ u ↦ ξ (e u) : ((ℤ × ℤ) → SiteState) → (ℤ × ℤ) → SiteState) :=
    Measurable.of_eval fun u ↦ measurable_pi_apply (e u)
  have hset : ((fun ξ u ↦ ξ (e u)) ⁻¹' {ξ | IsSafeBlock m k ε δ p z ξ}) =
      {ξ | IsSafeBlock m k ε δ p z (negFstCfg ξ)} := by
    ext ξ; rfl
  rw [← hset, ← map_measureReal_apply hm (measurableSet_isSafeBlock m k ε δ p z), hmap]

/-- 180-degree rotation `(x, y) ↦ (-x, -y)` on configurations (`UpperBound` SE corridor). -/
def negFstNegSndCfg (ξ : (ℤ × ℤ) → SiteState) : (ℤ × ℤ) → SiteState :=
  fun u ↦ ξ (-u.1, -u.2)

@[simp] lemma negFstNegSndCfg_apply (ξ : (ℤ × ℤ) → SiteState) (u : ℤ × ℤ) :
    negFstNegSndCfg ξ u = ξ (-u.1, -u.2) := by rfl

lemma negFstNegSndCfg_eq_comp (ξ : (ℤ × ℤ) → SiteState) :
    negFstNegSndCfg ξ = negFstCfg (negSndCfg ξ) := by rfl

lemma mbpVertAugStep_comp_negFstNegSnd (ξ : (ℤ × ℤ) → SiteState) :
    mbpVertAugStep (negFstNegSndCfg ξ) = negFstNegSndCfg (mbpVertAugStep ξ) := by
  rw [negFstNegSndCfg_eq_comp, mbpVertAugStep_comp_negFst, mbpVertAugStep_comp_negSnd]
  rfl

lemma mbpVertAugStep_comp_translate (v : ℤ × ℤ) (ξ : (ℤ × ℤ) → SiteState) :
    mbpVertAugStep (fun x ↦ ξ (x + v)) = fun x ↦ mbpVertAugStep ξ (x + v) := by
  ext x
  have hW : (x.1 - 1, x.2) + v = ((x + v).1 - 1, (x + v).2) := Prod.ext (by simp; omega) (by simp)
  have hE : (x.1 + 1, x.2) + v = ((x + v).1 + 1, (x + v).2) := Prod.ext (by simp; omega) (by simp)
  have hS : (x.1, x.2 - 1) + v = ((x + v).1, (x + v).2 - 1) := Prod.ext (by simp) (by simp; omega)
  have hN : (x.1, x.2 + 1) + v = ((x + v).1, (x + v).2 + 1) := Prod.ext (by simp) (by simp; omega)
  exact mbpVertAugStep_congr_of rfl
    (by simp [hW, hE]) (by simp [hS, hN]) (by simp [hS, hN])

lemma measurableSet_blockSigma_isSafeBlock_comp_equiv (m k : ℕ) (ε δ p : ℝ) (z : ℤ × ℤ)
    (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i)
      ((safeBlockFootprint m k ε δ p z).image e : Set (ℤ × ℤ))]
      {ξ | IsSafeBlock m k ε δ p z (fun u ↦ ξ (e u))} := by
  have hmeas : Measurable[TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i)
      ((safeBlockFootprint m k ε δ p z).image e : Set (ℤ × ℤ)),
      TauCeti.Probability.blockSigma
      (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i)
      (safeBlockFootprint m k ε δ p z : Set (ℤ × ℤ))] (fun ξ u ↦ ξ (e u)) := by
    rw [TauCeti.Probability.blockSigma_eq_comap_restrict
        (Z := fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i)
        (S := (safeBlockFootprint m k ε δ p z : Set (ℤ × ℤ))),
      measurable_comap_iff]
    refine @Measurable.of_eval _ _ _
      (TauCeti.Probability.blockSigma (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i)
        ((safeBlockFootprint m k ε δ p z).image e : Set (ℤ × ℤ))) _ _ fun u ↦ ?_
    have hu : e u.1 ∈ ((safeBlockFootprint m k ε δ p z).image e : Set (ℤ × ℤ)) := by
      simp only [Finset.mem_coe, Finset.mem_image]
      exact ⟨u.1, u.2, rfl⟩
    exact TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) hu
  exact (measurableSet_blockSigma_isSafeBlock m k ε δ p z).preimage hmeas

lemma pollutedMeasure_real_isSafeBlock_comp_equiv (m k : ℕ) (ε δ p q : ℝ) (z : ℤ × ℤ)
    (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) :
    (pollutedMeasure p q).real {ξ | IsSafeBlock m k ε δ p z (fun u ↦ ξ (e u))} =
      (pollutedMeasure p q).real {ξ | IsSafeBlock m k ε δ p z ξ} := by
  have hmap := pollutedMeasure_map_equiv p q e
  have hm : Measurable (fun ξ u ↦ ξ (e u) : ((ℤ × ℤ) → SiteState) → (ℤ × ℤ) → SiteState) :=
    Measurable.of_eval fun u ↦ measurable_pi_apply (e u)
  have hset : ((fun (ξ : (ℤ × ℤ) → SiteState) u ↦ ξ (e u)) ⁻¹'
      {ξ | IsSafeBlock m k ε δ p z ξ}) =
      {ξ | IsSafeBlock m k ε δ p z (fun u ↦ ξ (e u))} := by
    ext ξ; rfl
  rw [← hset, ← map_measureReal_apply hm (measurableSet_isSafeBlock m k ε δ p z), hmap]

/-! ### Lemma 2.1: high-probability existence of safe blocks (`main.tex:348-385`) -/

private lemma exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ x⁻¹ := by
  have h1 : x < Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg]
  exact inv_anti₀ hx h1.le

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
    rw [← Real.exp_add] at hmul
    norm_num at hmul
    linarith
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h2

private lemma exp_neg_two_mul_le_one_sub {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    Real.exp (-(2 * p)) ≤ 1 - p := by
  have h1 : p + 1 ≤ Real.exp p := Real.add_one_le_exp p
  have hsq : (1 + p) ^ 2 ≤ Real.exp (2 * p) := by
    calc (1 + p) ^ 2 ≤ (Real.exp p) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      _ = Real.exp p * Real.exp p := sq _
      _ = Real.exp (2 * p) := by rw [← Real.exp_add]; ring_nf
  have hprod : 1 ≤ (1 - p) * Real.exp (2 * p) := by
    have hp2 : p ^ 2 ≤ p / 2 := by nlinarith
    have hid : (1 - p) * (1 + p) ^ 2 = 1 + p * (1 - p - p ^ 2) := by ring
    have hpoly : 1 ≤ (1 - p) * (1 + p) ^ 2 := by
      rw [hid]
      linarith [mul_nonneg hp0 (show 0 ≤ 1 - p - p ^ 2 by linarith)]
    exact hpoly.trans (mul_le_mul_of_nonneg_left hsq (by linarith))
  have hexp := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-(2 * p))).le
  have hcancel : (1 - p) * Real.exp (2 * p) * Real.exp (-(2 * p)) = 1 - p := by
    rw [mul_assoc, ← Real.exp_add]; simp
  linarith

private lemma measureReal_closed_compl_cylinder {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) {P : Finset (ℤ × ℤ)} {x : ℤ × ℤ} (hxP : x ∉ P) :
    (pollutedMeasure p q).real {ξ | ξ x = .closed ∧ ∀ y ∈ P, ξ y ≠ .closed} =
      q * (1 - q) ^ P.card := by
  classical
  let A : (ℤ × ℤ) → Set SiteState := fun w ↦ if w = x then {.closed} else ({.closed}ᶜ)
  have hset : {ξ : (ℤ × ℤ) → SiteState | ξ x = .closed ∧ ∀ y ∈ P, ξ y ≠ .closed} =
      {ξ | ∀ w ∈ insert x P, ξ w ∈ A w} := by
    ext ξ; simp only [Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp, A, ↓reduceIte,
      Set.mem_singleton_iff]
    exact and_congr_right fun _ ↦ forall₂_congr fun y hy ↦ by
      have hyx : y ≠ x := fun h ↦ hxP (h ▸ hy); simp [hyx]
  rw [hset, pollutedMeasure_real_cylinder, Finset.prod_insert hxP]
  simp only [A, ↓reduceIte, pollutedSiteMeasure_real_closed hp hq hpq]
  congr 1
  calc ∏ w ∈ P, (pollutedSiteMeasure p q).real (A w)
      = ∏ _w ∈ P, (1 - q) := Finset.prod_congr rfl fun w hw ↦ by
        have hwx : w ≠ x := fun h ↦ hxP (h ▸ hw)
        simp [A, hwx, pollutedSiteMeasure_real_compl_closed hp hq hpq]
    _ = (1 - q) ^ P.card := by simp

private lemma measureReal_firstClosed_inter_occupied_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) (hqhalf : q ≤ 1 / 2) {P : Finset (ℤ × ℤ)} {x u : ℤ × ℤ} (hxP : x ∉ P) :
    (pollutedMeasure p q).real
        ({ξ | ξ x = .closed ∧ ∀ y ∈ P, ξ y ≠ .closed} ∩ {ξ | ξ u = .occupied}) ≤
      2 * p * (pollutedMeasure p q).real {ξ | ξ x = .closed ∧ ∀ y ∈ P, ξ y ≠ .closed} := by
  classical
  have hEx := measureReal_closed_compl_cylinder hp hq hpq hxP
  by_cases hux : u = x
  · subst hux
    have hempty : ({ξ : (ℤ × ℤ) → SiteState | ξ u = .closed ∧ ∀ y ∈ P, ξ y ≠ .closed} ∩
        {ξ | ξ u = .occupied}) = ∅ := by
      ext ξ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, _⟩, h2⟩; rw [h1] at h2; exact absurd h2 (by decide)
    rw [hempty, measureReal_empty]
    exact mul_nonneg (by linarith) measureReal_nonneg
  · let P' := P.erase u
    have hxP' : x ∉ P' := fun h ↦ hxP (Finset.mem_of_mem_erase h)
    have huP' : u ∉ P' := Finset.notMem_erase u P
    have hu_ins : u ∉ insert x P' := by simp [hux, huP']
    let B : (ℤ × ℤ) → Set SiteState :=
      fun w ↦ if w = u then {.occupied} else if w = x then {.closed} else ({.closed}ᶜ)
    have hset : ({ξ : (ℤ × ℤ) → SiteState | ξ x = .closed ∧ ∀ y ∈ P, ξ y ≠ .closed} ∩
        {ξ | ξ u = .occupied}) = {ξ | ∀ w ∈ insert u (insert x P'), ξ w ∈ B w} := by
      ext ξ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert,
        forall_eq_or_imp, B]
      refine ⟨fun ⟨⟨hxc, hall⟩, huo⟩ ↦ ⟨by simp [huo], by simp [Ne.symm hux, hxc], fun w hw ↦ ?_⟩,
        fun ⟨huo, hxc, hall⟩ ↦ ⟨⟨by simpa [Ne.symm hux] using hxc, fun y hy ↦ ?_⟩,
          by simpa using huo⟩⟩
      · have hwu : w ≠ u := fun h ↦ huP' (h ▸ hw)
        have hwx : w ≠ x := fun h ↦ hxP' (h ▸ hw)
        simp [hwu, hwx, hall w (Finset.mem_of_mem_erase hw)]
      · by_cases hyu : y = u
        · have huo' : ξ u = .occupied := by simpa using huo
          rw [hyu, huo']; decide
        · have hyP' : y ∈ P' := Finset.mem_erase.mpr ⟨hyu, hy⟩
          have hyx : y ≠ x := fun h ↦ hxP (h ▸ hy)
          simpa [B, hyu, hyx] using hall y hyP'
    rw [hset, pollutedMeasure_real_cylinder, Finset.prod_insert hu_ins, Finset.prod_insert hxP']
    have hBu : (pollutedSiteMeasure p q).real (B u) = p := by
      simp [B, pollutedSiteMeasure_real_occupied hp hq hpq]
    have hBx : (pollutedSiteMeasure p q).real (B x) = q := by
      simp [B, Ne.symm hux, pollutedSiteMeasure_real_closed hp hq hpq]
    have hBP' : ∏ w ∈ P', (pollutedSiteMeasure p q).real (B w) = (1 - q) ^ P'.card := by
      calc ∏ w ∈ P', (pollutedSiteMeasure p q).real (B w)
          = ∏ _w ∈ P', (1 - q) := Finset.prod_congr rfl fun w hw ↦ by
            have hwu : w ≠ u := fun h ↦ huP' (h ▸ hw)
            have hwx : w ≠ x := fun h ↦ hxP' (h ▸ hw)
            simp [B, hwu, hwx, pollutedSiteMeasure_real_compl_closed hp hq hpq]
        _ = (1 - q) ^ P'.card := by simp
    rw [hBu, hBx, hBP', hEx]
    by_cases huP : u ∈ P
    · rw [(Finset.card_erase_add_one huP).symm, pow_succ]
      have hnonneg : 0 ≤ p * q * (1 - q) ^ P'.card :=
        mul_nonneg (mul_nonneg hp hq) (pow_nonneg (by linarith) _)
      nlinarith
    · rw [show P' = P from Finset.erase_eq_of_notMem huP]
      have hnonneg : 0 ≤ p * (q * (1 - q) ^ P.card) :=
        mul_nonneg hp (mul_nonneg hq (pow_nonneg (by linarith) _))
      linarith

private lemma measureReal_exists_closed_not_s2_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) (hqhalf : q ≤ 1 / 2) (U : Finset (ℤ × ℤ))
    (V : (ℤ × ℤ) → Finset (ℤ × ℤ)) (K_V : ℕ) (hV : ∀ x ∈ U, (V x).card ≤ K_V) :
    (pollutedMeasure p q).real
        {ξ | (∃ x ∈ U, ξ x = .closed) ∧
          ∀ x ∈ U, ξ x = .closed → ∃ u ∈ V x, ξ u = .occupied} ≤
      2 * p * (K_V : ℝ) := by
  classical
  let l := U.toList
  have hnodup : l.Nodup := U.nodup_toList
  let E : Fin l.length → Set ((ℤ × ℤ) → SiteState) := fun i ↦
    {ξ | ξ (l.get i) = .closed ∧ ∀ y ∈ (l.take i.1).toFinset, ξ y ≠ .closed}
  let Bad : Fin l.length → Set ((ℤ × ℤ) → SiteState) := fun i ↦
    E i ∩ {ξ | ∃ u ∈ V (l.get i), ξ u = .occupied}
  have hsub : {ξ : (ℤ × ℤ) → SiteState | (∃ x ∈ U, ξ x = .closed) ∧
      ∀ x ∈ U, ξ x = .closed → ∃ u ∈ V x, ξ u = .occupied} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin l.length)), Bad i := by
    rintro ξ ⟨⟨x, hxU, hxc⟩, hall⟩
    have hxl : x ∈ l := Finset.mem_toList.mpr hxU
    have hex : ∃ n : ℕ, ∃ hn : n < l.length, ξ l[n] = .closed := by
      obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hxl
      exact ⟨n, hn, hxc⟩
    let n := Nat.find hex
    obtain ⟨hn, hnc⟩ := Nat.find_spec hex
    refine Set.mem_biUnion (Finset.mem_univ (⟨n, hn⟩ : Fin l.length)) ⟨⟨hnc, ?_⟩, ?_⟩
    · intro y hy
      have hytake : y ∈ l.take n := List.mem_toFinset.mp hy
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hytake
      have hjn : j < n := by
        have := l.length_take_le n
        omega
      have hjlt : j < l.length := lt_trans hjn hn
      have hnot := Nat.find_min hex hjn
      intro hc
      apply hnot
      refine ⟨hjlt, ?_⟩
      simpa [List.getElem_take] using hc
    · exact hall (l.get ⟨n, hn⟩) (Finset.mem_toList.mp (List.get_mem l ⟨n, hn⟩)) hnc
  have hE_meas : ∀ i : Fin l.length, MeasurableSet (E i) := by
    intro i
    have h1 : MeasurableSet {ξ : (ℤ × ℤ) → SiteState | ξ (l.get i) = .closed} :=
      (measurableSet_singleton _).preimage (measurable_pi_apply _)
    have h2 : MeasurableSet {ξ : (ℤ × ℤ) → SiteState |
        ∀ y ∈ (l.take i.1).toFinset, ξ y ≠ .closed} := by
      have : {ξ : (ℤ × ℤ) → SiteState | ∀ y ∈ (l.take i.1).toFinset, ξ y ≠ .closed} =
          ⋂ y ∈ (l.take i.1).toFinset, {ξ | ξ y ≠ .closed} := by ext; simp
      rw [this]
      exact Finset.measurableSet_biInter _ fun y _ ↦
        (measurableSet_singleton _).compl.preimage (measurable_pi_apply y)
    exact h1.inter h2
  have hE_disj :
      ((Finset.univ : Finset (Fin l.length)) : Set (Fin l.length)).PairwiseDisjoint E := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro ξ hξi hξj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hmem : l.get i ∈ (l.take j.1).toFinset := by
        rw [List.mem_toFinset, List.mem_iff_getElem]
        exact ⟨i.1, by simp [hlt], by simp⟩
      exact hξj.2 _ hmem hξi.1
    · have hmem : l.get j ∈ (l.take i.1).toFinset := by
        rw [List.mem_toFinset, List.mem_iff_getElem]
        exact ⟨j.1, by simp [hgt], by simp⟩
      exact hξi.2 _ hmem hξj.1
  have hBad_bound : ∀ i : Fin l.length,
      (pollutedMeasure p q).real (Bad i) ≤
        2 * p * (K_V : ℝ) * (pollutedMeasure p q).real (E i) := by
    intro i
    have hget_not_mem : l.get i ∉ (l.take i.1).toFinset := by
      rw [List.mem_toFinset]
      intro hmem
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
      have hji : j < i.1 := by have := l.length_take_le i.1; omega
      have hget_eq : l.get ⟨j, lt_trans hji i.2⟩ = l.get i := by
        simpa [List.getElem_take] using heq
      have hidx := (List.nodup_iff_injective_get.mp hnodup) hget_eq
      exact absurd (congrArg Fin.val hidx) (by simp [hji.ne])
    have hunion : Bad i = ⋃ u ∈ V (l.get i), (E i ∩ {ξ | ξ u = .occupied}) := by
      ext ξ; simp [Bad, Set.mem_inter_iff]
    calc (pollutedMeasure p q).real (Bad i)
        ≤ ∑ u ∈ V (l.get i), (pollutedMeasure p q).real (E i ∩ {ξ | ξ u = .occupied}) := by
          rw [hunion]; exact measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _u ∈ V (l.get i), (2 * p * (pollutedMeasure p q).real (E i)) :=
          Finset.sum_le_sum fun u _ ↦
            measureReal_firstClosed_inter_occupied_le hp hq hpq hqhalf hget_not_mem
      _ = ((V (l.get i)).card : ℝ) * (2 * p * (pollutedMeasure p q).real (E i)) := by simp
      _ ≤ (K_V : ℝ) * (2 * p * (pollutedMeasure p q).real (E i)) := by
          have hmemU : l.get i ∈ U := Finset.mem_toList.mp (List.get_mem l i)
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hV _ hmemU))
            (mul_nonneg (by linarith) measureReal_nonneg)
      _ = 2 * p * (K_V : ℝ) * (pollutedMeasure p q).real (E i) := by ring
  have hunion_le_one : (pollutedMeasure p q).real
      (⋃ i ∈ (Finset.univ : Finset (Fin l.length)), E i) ≤ 1 := by
    calc (pollutedMeasure p q).real (⋃ i ∈ (Finset.univ : Finset (Fin l.length)), E i)
        ≤ (pollutedMeasure p q).real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp
  calc (pollutedMeasure p q).real
        {ξ | (∃ x ∈ U, ξ x = .closed) ∧ ∀ x ∈ U, ξ x = .closed → ∃ u ∈ V x, ξ u = .occupied}
      ≤ (pollutedMeasure p q).real (⋃ i ∈ (Finset.univ : Finset (Fin l.length)), Bad i) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ i : Fin l.length, (pollutedMeasure p q).real (Bad i) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ i : Fin l.length, 2 * p * (K_V : ℝ) * (pollutedMeasure p q).real (E i) :=
        Finset.sum_le_sum fun i _ ↦ hBad_bound i
    _ = 2 * p * (K_V : ℝ) * ∑ i : Fin l.length, (pollutedMeasure p q).real (E i) := by
        rw [← Finset.mul_sum]
    _ = 2 * p * (K_V : ℝ) *
        (pollutedMeasure p q).real (⋃ i ∈ (Finset.univ : Finset (Fin l.length)), E i) := by
        rw [measureReal_biUnion_finset hE_disj (fun i _ ↦ hE_meas i) (fun _ _ ↦ measure_ne_top _ _)]
    _ ≤ 2 * p * (K_V : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hunion_le_one (by positivity)
    _ = 2 * p * (K_V : ℝ) := mul_one _

private lemma measureReal_s3_compl_le {m k : ℕ} (hm1 : 1 ≤ m) (hk : 2 ≤ k)
    {ε η' p q : ℝ} (hε : 0 < ε) (hη' : 0 < η') (hp : 0 < p) (hp_half : p ≤ 1 / 2)
    (hq0 : 0 ≤ q) (hpq : p + q ≤ 1)
    (hp_s3 : p ≤ (ε * η' / (3 * (m : ℝ))) ^ 2) (z : ℤ × ℤ) :
    let δ := 1 / (4 * (m : ℝ) * (k : ℝ))
    let N := blockHeight m ε p
    let T := ⌈ε / ((m : ℝ) * p)⌉₊
    (pollutedMeasure p q).real
      {ξ | ∃ j ∈ Finset.range T,
        ∀ u ∈ horizProtRect m k δ p z ((N : ℤ) * z.2 + (m : ℤ) * j), ξ u ≠ .occupied}ᶜ ≤
      η' / 3 := by
  intro δ N T
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hδ : 0 < δ := by positivity
  have hpinv_ge_two : (2 : ℝ) ≤ p⁻¹ := by rw [le_inv_comm₀ (by norm_num) hp]; linarith
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log p⁻¹ :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hpinv_ge_two)
  let W_H := horizProtWidth k δ p
  let Wj : ℕ → Finset (ℤ × ℤ) := fun j ↦ horizProtRect m k δ p z ((N : ℤ) * z.2 + (m : ℤ) * j)
  let Fj : ℕ → Set ((ℤ × ℤ) → SiteState) := fun j ↦ {ξ | ∃ u ∈ Wj j, ξ u = .occupied}
  have hE3c_eq : {ξ : (ℤ × ℤ) → SiteState | ∃ j ∈ Finset.range T,
      ∀ u ∈ Wj j, ξ u ≠ .occupied}ᶜ = ⋂ j ∈ Finset.range T, Fj j := by
    ext ξ; simp [Fj, Wj]
  have hWj_disj : ((Finset.range T : Finset ℕ) : Set ℕ).Pairwise
      (Function.onFun Disjoint fun j ↦ (Wj j : Set (ℤ × ℤ))) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro u hui huj
    simp only [Finset.mem_coe, Wj, horizProtRect_def, mem_rectFinset_iff] at hui huj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hij' : (i : ℤ) + 1 ≤ (j : ℤ) := by exact_mod_cast hlt
      have : (m : ℤ) * (i : ℤ) + (m : ℤ) ≤ (m : ℤ) * (j : ℤ) := by nlinarith
      linarith [hui.2.2, huj.2.1]
    · have hji' : (j : ℤ) + 1 ≤ (i : ℤ) := by exact_mod_cast hgt
      have : (m : ℤ) * (j : ℤ) + (m : ℤ) ≤ (m : ℤ) * (i : ℤ) := by nlinarith
      linarith [huj.2.2, hui.2.1]
  have hFj_meas : ∀ j ∈ Finset.range T,
      MeasurableSet[TauCeti.Probability.blockSigma
        (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (Wj j : Set (ℤ × ℤ))] (Fj j) := by
    intro j _
    have : Fj j = ⋃ u ∈ Wj j, ((fun ξ ↦ ξ u) ⁻¹' ({.occupied} : Set SiteState)) := by
      ext; simp [Fj]
    rw [this]
    refine Finset.measurableSet_biUnion _ fun u hu ↦
      (MeasurableSpace.measurableSet_top (s := ({.occupied} : Set SiteState))).preimage
        (TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (Finset.mem_coe.mpr hu))
  have hFj_prob : ∀ j, (pollutedMeasure p q).real (Fj j) = 1 - (1 - p) ^ (W_H * m) := by
    intro j
    have hcompl : (Fj j)ᶜ = {ξ | ∀ u ∈ Wj j, ξ u ≠ .occupied} := by ext; simp [Fj]
    have hmeas_amb : MeasurableSet (Fj j) := by
      have : Fj j = ⋃ u ∈ Wj j, {ξ | ξ u = .occupied} := by ext; simp [Fj]
      rw [this]
      exact Finset.measurableSet_biUnion _ fun u _ ↦
        (measurableSet_singleton _).preimage (measurable_pi_apply u)
    have hc := probReal_compl_eq_one_sub hmeas_amb (μ := pollutedMeasure p q)
    rw [hcompl, pollutedMeasure_real_all_not_occupied hp.le hq0 hpq (Wj j)] at hc
    dsimp only [Wj, W_H] at hc ⊢
    rw [horizProtRect_def, card_rectFinset] at hc
    linarith
  rw [hE3c_eq, pollutedMeasure_def,
    ProbabilityTheory.infinitePi_measureReal_biInter_eq_prod _ hWj_disj hFj_meas,
    ← pollutedMeasure_def]
  have hprod_eq : (∏ j ∈ Finset.range T, (pollutedMeasure p q).real (Fj j)) =
      (1 - (1 - p) ^ (W_H * m)) ^ T := by
    calc ∏ j ∈ Finset.range T, (pollutedMeasure p q).real (Fj j)
        = ∏ _j ∈ Finset.range T, (1 - (1 - p) ^ (W_H * m)) :=
          Finset.prod_congr rfl fun j _ ↦ hFj_prob j
      _ = (1 - (1 - p) ^ (W_H * m)) ^ T := by simp
  rw [hprod_eq]
  have hsqrt_le : Real.sqrt p ≤ (1 - p) ^ (W_H * m) := by
    have hM_ub : (blockWidth δ p : ℝ) ≤ δ * p⁻¹ * Real.log p⁻¹ :=
      Nat.floor_le (by positivity)
    have hexp_pow : Real.exp (-(2 * p * ((W_H * m : ℕ) : ℝ))) ≤ (1 - p) ^ (W_H * m) := by
      calc Real.exp (-(2 * p * ((W_H * m : ℕ) : ℝ)))
          = (Real.exp (-(2 * p))) ^ (W_H * m) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ (1 - p) ^ (W_H * m) :=
            pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_mul_le_one_sub hp.le hp_half) _
    have hexp_arg : 2 * p * ((W_H * m : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * Real.log p⁻¹ := by
      have hWM : ((W_H * m : ℕ) : ℝ) = (k : ℝ) * (m : ℝ) * (blockWidth δ p : ℝ) := by
        dsimp only [W_H]; rw [horizProtWidth_def]; push_cast; ring
      rw [hWM]
      calc 2 * p * ((k : ℝ) * (m : ℝ) * (blockWidth δ p : ℝ))
          ≤ 2 * p * ((k : ℝ) * (m : ℝ) * (δ * p⁻¹ * Real.log p⁻¹)) := by gcongr
        _ = (2 * (m : ℝ) * (k : ℝ) * δ) * Real.log p⁻¹ := by field_simp [hp.ne']
        _ = (1 / 2 : ℝ) * Real.log p⁻¹ := by
            have : 2 * (m : ℝ) * (k : ℝ) * δ = 1 / 2 := by
              dsimp only [δ]; field_simp [hm_pos.ne', hk_pos.ne']; ring
            rw [this]
    have hsqrt_eq : Real.sqrt p = Real.exp (-((1 / 2 : ℝ) * Real.log p⁻¹)) := by
      have h1 : -((1 / 2 : ℝ) * Real.log p⁻¹) = Real.log (Real.sqrt p) := by
        rw [Real.log_inv, Real.log_sqrt hp.le]; ring
      rw [h1, Real.exp_log (Real.sqrt_pos.mpr hp)]
    calc Real.sqrt p = Real.exp (-((1 / 2 : ℝ) * Real.log p⁻¹)) := hsqrt_eq
      _ ≤ Real.exp (-(2 * p * ((W_H * m : ℕ) : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ (1 - p) ^ (W_H * m) := hexp_pow
  have hbase_nonneg : 0 ≤ 1 - (1 - p) ^ (W_H * m) := by
    have hpow : (1 - p) ^ (W_H * m) ≤ (1 : ℝ) ^ (W_H * m) :=
      pow_le_pow_left₀ (by linarith) (by linarith) (W_H * m)
    rw [one_pow] at hpow
    linarith
  have hT_sqrt : 3 / η' ≤ (T : ℝ) * Real.sqrt p := by
    have hsp_le : Real.sqrt p ≤ ε * η' / (3 * (m : ℝ)) := by
      have := Real.sqrt_le_sqrt hp_s3
      rwa [Real.sqrt_sq (by positivity)] at this
    have hsp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
    have h1 : 3 / η' ≤ (ε / (m : ℝ)) / Real.sqrt p := by
      rw [le_div_iff₀ hsp_pos]
      calc 3 / η' * Real.sqrt p ≤ 3 / η' * (ε * η' / (3 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hsp_le (by positivity)
        _ = ε / (m : ℝ) := by field_simp [hη'.ne', hm_pos.ne']
    have h2 : (ε / (m : ℝ)) / Real.sqrt p ≤ (T : ℝ) * Real.sqrt p := by
      have hTc : ε / ((m : ℝ) * p) ≤ (T : ℝ) := Nat.le_ceil _
      have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp.le
      have hid : (ε / (m : ℝ)) / Real.sqrt p = (ε / ((m : ℝ) * p)) * Real.sqrt p := by
        rw [div_eq_iff hsp_pos.ne']
        symm
        calc (ε / ((m : ℝ) * p)) * Real.sqrt p * Real.sqrt p
            = (ε / ((m : ℝ) * p)) * (Real.sqrt p * Real.sqrt p) := by ring
          _ = (ε / ((m : ℝ) * p)) * p := by rw [hsq]
          _ = ε / (m : ℝ) := by field_simp [hm_pos.ne', hp.ne']
      rw [hid]
      exact mul_le_mul_of_nonneg_right hTc hsp_pos.le
    exact h1.trans h2
  have hexp_step : 1 - (1 - p) ^ (W_H * m) ≤ Real.exp (-Real.sqrt p) := by
    have hadd := Real.add_one_le_exp (-Real.sqrt p)
    linarith
  calc (1 - (1 - p) ^ (W_H * m)) ^ T
      ≤ (Real.exp (-Real.sqrt p)) ^ T := pow_le_pow_left₀ hbase_nonneg hexp_step T
    _ = Real.exp (-((T : ℝ) * Real.sqrt p)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-(3 / η')) := Real.exp_le_exp.mpr (neg_le_neg hT_sqrt)
    _ ≤ (3 / η')⁻¹ := exp_neg_le_inv (by positivity)
    _ = η' / 3 := by field_simp

private lemma vertProtHeight_le_two_mul_of_le {m k : ℕ} (hm1 : 1 ≤ m) {ε p : ℝ} (hp : 0 < p)
    (hp_epsm : p ≤ ε / (m : ℝ)) :
    (vertProtHeight k ε p : ℝ) ≤ 2 * (k : ℝ) * ε * p⁻¹ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hep_ge_m : (m : ℝ) ≤ ε * p⁻¹ := by
    have hpm : p * (m : ℝ) ≤ ε := (le_div_iff₀ hm_pos).mp hp_epsm
    calc (m : ℝ) = (p * (m : ℝ)) * p⁻¹ := by field_simp [hp.ne']
      _ ≤ ε * p⁻¹ := mul_le_mul_of_nonneg_right hpm (inv_nonneg.mpr hp.le)
  have h1 : (1 : ℝ) ≤ ε * p⁻¹ := le_trans (by exact_mod_cast hm1) hep_ge_m
  have hlt : (⌈ε * p⁻¹⌉₊ : ℝ) < ε * p⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hceil : (⌈ε * p⁻¹⌉₊ : ℝ) ≤ 2 * (ε * p⁻¹) := by linarith
  rw [vertProtHeight_def, Nat.cast_mul]
  nlinarith

private noncomputable def upperInnerHalf (m : ℕ) (ε δ p : ℝ) (z : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  rectFinset ((blockWidth δ p : ℤ) * z.1 + ((m / 2 : ℕ) : ℤ))
    ((blockHeight m ε p : ℤ) * z.2 + (blockHeight m ε p / 2 : ℕ))
    (blockWidth δ p - 2 * (m / 2)) (blockHeight m ε p / 2)

private noncomputable def eventE12 (m k : ℕ) (ε δ p : ℝ) (z : ℤ × ℤ) :
    Set ((ℤ × ℤ) → SiteState) :=
  {ξ | ∃ x ∈ upperInnerHalf m ε δ p z,
    ξ x = .closed ∧ ∀ u ∈ vertProtRect m k ε p z x, ξ u ≠ .occupied}

private lemma measureReal_e12_compl_le_small_q {m k : ℕ} (hm1 : 1 ≤ m) (hk : 2 ≤ k)
    {η' p q : ℝ} (hη' : 0 < η') (hp : 0 < p) (hq0 : 0 ≤ q) (hpq : p + q ≤ 1) (hqhalf : q ≤ 1 / 2)
    (hp_half : p ≤ 1 / 2) (z : ℤ × ℤ) :
    let h := m / 2
    let K₀ := ⌈6 / η'⌉₊
    let ε := η' / (12 * (K₀ : ℝ) * (m : ℝ) * (k : ℝ))
    let δ := 1 / (4 * (m : ℝ) * (k : ℝ))
    let C := 6 / (δ * ε * η')
    C * p ^ 2 / Real.log (1 / p) ≤ q →
    p ≤ ε / (m : ℝ) →
    4 * h + 2 + K₀ ≤ blockWidth δ p →
    (pollutedMeasure p q).real (eventE12 m k ε δ p z)ᶜ ≤ 2 * η' / 3 := by
  intro h K₀ ε δ C hqC hp_epsm hM_ge_nat
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hK₀_pos : 1 ≤ K₀ := Nat.ceil_pos.mpr (by positivity)
  have hε : 0 < ε := by positivity
  have hδ : 0 < δ := by positivity
  have hpinv_ge_two : (2 : ℝ) ≤ p⁻¹ := by rw [le_inv_comm₀ (by norm_num) hp]; linarith
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log p⁻¹ :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hpinv_ge_two)
  have hlog_pos : 0 < Real.log p⁻¹ := by linarith
  let U := upperInnerHalf m ε δ p z
  let E12 := eventE12 m k ε δ p z
  have hU_card : (1 / 2 : ℝ) * δ * ε * (p ^ 2)⁻¹ * Real.log p⁻¹ ≤ (U.card : ℝ) := by
    dsimp only [U, upperInnerHalf]
    rw [card_rectFinset, Nat.cast_mul]
    have hM_real_gt : δ * p⁻¹ * Real.log p⁻¹ - 1 < (blockWidth δ p : ℝ) := Nat.sub_one_lt_floor _
    have hw : (1 / 2 : ℝ) * (δ * p⁻¹ * Real.log p⁻¹) ≤ ((blockWidth δ p - 2 * h : ℕ) : ℝ) := by
      have hle : 2 * h ≤ blockWidth δ p := by omega
      have hK_ge : (1 : ℝ) ≤ K₀ := by exact_mod_cast hK₀_pos
      have hM_ge_r : (4 * (h : ℝ) + 2 + 1 : ℝ) ≤ blockWidth δ p := by
        have : 4 * h + 2 + 1 ≤ blockWidth δ p := by omega
        exact_mod_cast this
      rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    have hh : ε * p⁻¹ ≤ ((blockHeight m ε p / 2 : ℕ) : ℝ) := by
      rw [blockHeight_div_two, Nat.cast_mul]
      calc ε * p⁻¹ = (m : ℝ) * (ε / ((m : ℝ) * p)) := by field_simp [hm_pos.ne', hp.ne']
        _ ≤ (m : ℝ) * (⌈ε / ((m : ℝ) * p)⌉₊ : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.le_ceil _) hm_pos.le
    have hid : (1 / 2 : ℝ) * δ * ε * (p ^ 2)⁻¹ * Real.log p⁻¹ =
        ((1 / 2 : ℝ) * (δ * p⁻¹ * Real.log p⁻¹)) * (ε * p⁻¹) := by
      field_simp [hp.ne']
    rw [hid]
    exact mul_le_mul hw hh (by positivity) (by positivity)
  have hqU : 3 / η' ≤ q * (U.card : ℝ) := by
    have hqC' : C * p ^ 2 / Real.log p⁻¹ ≤ q := by rwa [← one_div]
    have hprod : (C * p ^ 2 / Real.log p⁻¹) *
        ((1 / 2 : ℝ) * δ * ε * (p ^ 2)⁻¹ * Real.log p⁻¹) ≤ q * (U.card : ℝ) :=
      mul_le_mul hqC' hU_card (by positivity) hq0
    have hsimp : (C * p ^ 2 / Real.log p⁻¹) *
        ((1 / 2 : ℝ) * δ * ε * (p ^ 2)⁻¹ * Real.log p⁻¹) = 3 / η' := by
      have hp2_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne'
      have hlog_ne : Real.log p⁻¹ ≠ 0 := hlog_pos.ne'
      dsimp only [C]
      rw [← one_div] at hlog_ne ⊢
      field_simp [hlog_ne, hp2_ne, hδ.ne', hε.ne', hη'.ne']
      ring
    linarith
  have hS1_fail : (pollutedMeasure p q).real {ξ | ∀ x ∈ U, ξ x ≠ .closed} ≤ η' / 3 := by
    rw [pollutedMeasure_real_all_not_closed hp.le hq0 hpq U]
    have h1 : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
    calc (1 - q) ^ U.card
        ≤ (Real.exp (-q)) ^ U.card := pow_le_pow_left₀ (by linarith) h1 _
      _ = Real.exp (-(q * (U.card : ℝ))) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-(3 / η')) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ (3 / η')⁻¹ := exp_neg_le_inv (by positivity)
      _ = η' / 3 := by field_simp
  have hHV_le : (vertProtHeight k ε p : ℝ) ≤ 2 * (k : ℝ) * ε * p⁻¹ :=
    vertProtHeight_le_two_mul_of_le hm1 hp hp_epsm
  have hS12_fail : (pollutedMeasure p q).real
      {ξ | (∃ x ∈ U, ξ x = .closed) ∧
        ∀ x ∈ U, ξ x = .closed → ∃ u ∈ vertProtRect m k ε p z x, ξ u = .occupied} ≤
      η' / 3 := by
    have hVcard : ∀ x ∈ U, (vertProtRect m k ε p z x).card ≤ m * vertProtHeight k ε p :=
      fun x _ ↦ by rw [vertProtRect_def, card_rectFinset]
    calc (pollutedMeasure p q).real _
        ≤ 2 * p * ((m * vertProtHeight k ε p : ℕ) : ℝ) :=
          measureReal_exists_closed_not_s2_le hp.le hq0 hpq hqhalf U _ _ hVcard
      _ = 2 * p * (m : ℝ) * (vertProtHeight k ε p : ℝ) := by push_cast; ring
      _ ≤ 2 * p * (m : ℝ) * (2 * (k : ℝ) * ε * p⁻¹) := by gcongr
      _ = 4 * (m : ℝ) * (k : ℝ) * ε := by field_simp [hp.ne']; ring
      _ = η' / (3 * (K₀ : ℝ)) := by dsimp only [ε]; field_simp [hm_pos.ne', hk_pos.ne']; ring
      _ ≤ η' / 3 := by
          have hK1 : (1 : ℝ) ≤ K₀ := by exact_mod_cast hK₀_pos
          exact div_le_div_of_nonneg_left hη'.le (by positivity) (by linarith)
  have hcov : E12ᶜ ⊆ {ξ | ∀ x ∈ U, ξ x ≠ .closed} ∪
      {ξ | (∃ x ∈ U, ξ x = .closed) ∧
        ∀ x ∈ U, ξ x = .closed → ∃ u ∈ vertProtRect m k ε p z x, ξ u = .occupied} := by
    intro ξ hξ
    by_cases hall : ∀ x ∈ U, ξ x ≠ .closed
    · exact Or.inl hall
    · push Not at hall
      refine Or.inr ⟨hall, fun x hxU hxc ↦ ?_⟩
      by_contra hno
      push Not at hno
      exact hξ ⟨x, hxU, hxc, hno⟩
  calc (pollutedMeasure p q).real E12ᶜ
      ≤ (pollutedMeasure p q).real _ := measureReal_mono hcov (measure_ne_top _ _)
    _ ≤ _ + _ := measureReal_union_le _ _
    _ ≤ η' / 3 + η' / 3 := add_le_add hS1_fail hS12_fail
    _ = 2 * η' / 3 := by ring

private lemma measureReal_e12_compl_le_large_q {m k : ℕ} (hm1 : 1 ≤ m) (hk : 2 ≤ k)
    {η' p q : ℝ} (hη' : 0 < η') (hp : 0 < p) (hq0 : 0 ≤ q) (hpq : p + q ≤ 1) (hqhalf : 1 / 2 < q)
    (z : ℤ × ℤ) :
    let h := m / 2
    let K₀ := ⌈6 / η'⌉₊
    let ε := η' / (12 * (K₀ : ℝ) * (m : ℝ) * (k : ℝ))
    let δ := 1 / (4 * (m : ℝ) * (k : ℝ))
    p ≤ ε / (m : ℝ) →
    4 * h + 2 + K₀ ≤ blockWidth δ p →
    (pollutedMeasure p q).real
      {ξ | ∃ x ∈ rectFinset ((blockWidth δ p : ℤ) * z.1 + (h : ℤ))
        ((blockHeight m ε p : ℤ) * z.2 + (blockHeight m ε p / 2 : ℕ))
        (blockWidth δ p - 2 * h) (blockHeight m ε p / 2),
        ξ x = .closed ∧ ∀ u ∈ vertProtRect m k ε p z x, ξ u ≠ .occupied}ᶜ ≤
      2 * η' / 3 := by
  intro h K₀ ε δ hp_epsm hM_ge_nat
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hK₀_pos : 1 ≤ K₀ := Nat.ceil_pos.mpr (by positivity)
  have hε : 0 < ε := by positivity
  let U := upperInnerHalf m ε δ p z
  let E12 := eventE12 m k ε δ p z
  have hHV_le : (vertProtHeight k ε p : ℝ) ≤ 2 * (k : ℝ) * ε * p⁻¹ :=
    vertProtHeight_le_two_mul_of_le hm1 hp hp_epsm
  have hT_pos : 1 ≤ ⌈ε / ((m : ℝ) * p)⌉₊ :=
    Nat.ceil_pos.mpr (div_pos hε (mul_pos hm_pos hp))
  have hK₀_le_U : K₀ ≤ U.card := by
    dsimp only [U, upperInnerHalf]
    rw [card_rectFinset]
    have h1 : K₀ ≤ blockWidth δ p - 2 * h := by omega
    have h2 : 1 ≤ blockHeight m ε p / 2 := by
      rw [blockHeight_div_two]; exact Nat.mul_pos hm1 hT_pos
    exact le_trans h1 (Nat.le_mul_of_pos_right _ h2)
  obtain ⟨S₀, hS₀U, hS₀_card⟩ := Finset.exists_subset_card_eq hK₀_le_U
  have hcov : E12ᶜ ⊆ {ξ | ∀ x ∈ S₀, ξ x ≠ .closed} ∪
      (⋃ x ∈ S₀, ⋃ u ∈ vertProtRect m k ε p z x, {ξ | ξ u = .occupied}) := by
    intro ξ hξ
    by_cases hall : ∀ x ∈ S₀, ξ x ≠ .closed
    · exact Or.inl hall
    · push Not at hall
      rcases hall with ⟨x, hxS₀, hxc⟩
      have hex : ∃ u ∈ vertProtRect m k ε p z x, ξ u = .occupied := by
        by_contra hno
        push Not at hno
        exact hξ ⟨x, hS₀U hxS₀, hxc, hno⟩
      rcases hex with ⟨u, huV, huo⟩
      exact Or.inr (Set.mem_biUnion hxS₀ (Set.mem_biUnion huV huo))
  have h1 : (pollutedMeasure p q).real {ξ | ∀ x ∈ S₀, ξ x ≠ .closed} ≤ η' / 6 := by
    rw [pollutedMeasure_real_all_not_closed hp.le hq0 hpq S₀, hS₀_card]
    have hpow : (1 - q) ^ K₀ ≤ (1 / 2 : ℝ) ^ K₀ :=
      pow_le_pow_left₀ (by linarith) (by linarith) K₀
    have htwo : (K₀ : ℝ) ≤ (2 : ℝ) ^ K₀ := by
      exact_mod_cast (Nat.lt_two_pow_self (n := K₀)).le
    have hinv : (1 / 2 : ℝ) ^ K₀ ≤ (K₀ : ℝ)⁻¹ := by
      rw [one_div, inv_pow]
      exact inv_anti₀ (by positivity) htwo
    have hceil : 6 / η' ≤ (K₀ : ℝ) := Nat.le_ceil _
    have hKinv : (K₀ : ℝ)⁻¹ ≤ η' / 6 := by
      calc (K₀ : ℝ)⁻¹ ≤ (6 / η')⁻¹ := inv_anti₀ (by positivity) hceil
        _ = η' / 6 := by field_simp
    linarith
  have h2 : (pollutedMeasure p q).real
      (⋃ x ∈ S₀, ⋃ u ∈ vertProtRect m k ε p z x, {ξ | ξ u = .occupied}) ≤ η' / 3 := by
    calc (pollutedMeasure p q).real _
        ≤ ∑ x ∈ S₀, (pollutedMeasure p q).real
            (⋃ u ∈ vertProtRect m k ε p z x, {ξ | ξ u = .occupied}) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ x ∈ S₀, ∑ u ∈ vertProtRect m k ε p z x,
            (pollutedMeasure p q).real {ξ | ξ u = .occupied} :=
          Finset.sum_le_sum fun x _ ↦ measureReal_biUnion_finset_le _ _
      _ = ∑ x ∈ S₀, ∑ _u ∈ vertProtRect m k ε p z x, p := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
          have := pollutedMeasure_real_eval (p := p) (q := q) u ({.occupied} : Set SiteState)
          simpa [pollutedSiteMeasure_real_occupied hp.le hq0 hpq] using this
      _ = (K₀ : ℝ) * ((m : ℝ) * (vertProtHeight k ε p : ℝ)) * p := by
          simp only [Finset.sum_const, nsmul_eq_mul, vertProtRect_def, card_rectFinset,
            hS₀_card, Nat.cast_mul]
          ring
      _ ≤ (K₀ : ℝ) * ((m : ℝ) * (2 * (k : ℝ) * ε * p⁻¹)) * p := by gcongr
      _ = 2 * (K₀ : ℝ) * (m : ℝ) * (k : ℝ) * ε := by field_simp [hp.ne']
      _ = η' / 6 := by
          have hK_ne : (K₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK₀_pos).ne'
          dsimp only [ε]; field_simp [hK_ne, hm_pos.ne', hk_pos.ne']; ring
      _ ≤ η' / 3 := by linarith
  calc (pollutedMeasure p q).real E12ᶜ
      ≤ (pollutedMeasure p q).real _ := measureReal_mono hcov (measure_ne_top _ _)
    _ ≤ _ + _ := measureReal_union_le _ _
    _ ≤ η' / 6 + η' / 3 := add_le_add h1 h2
    _ ≤ 2 * η' / 3 := by linarith

/-- Explicit-$\delta$ form of Lemma 2.1 (`\label{lemma:protection}`, `main.tex:348-385`) fixing
$\delta = 1 / (4 m k)$ so macro-block widths satisfy $M \le \frac{1}{4 m k} p^{-1} \log(1/p)$. -/
theorem prob_isSafeBlock_ge_with_delta {m k : ℕ} (hm : Odd m) (hk : 2 ≤ k) {η : ℝ}
    (hη : 0 < η) :
    ∃ ε > 0, ∃ C > 0, ∃ p₀ > 0,
      let δ := 1 / (4 * (m : ℝ) * (k : ℝ))
      ∀ (z : ℤ × ℤ) {p q : ℝ},
        0 < p → p ≤ p₀ → p + q ≤ 1 → C * p ^ 2 / Real.log (1 / p) ≤ q →
        1 - η ≤ (pollutedMeasure p q).real {ξ | IsSafeBlock m k ε δ p z ξ} := by
  have hm1 : 1 ≤ m := hm.pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm.pos
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let h : ℕ := m / 2
  have hmh : 2 * h + 1 = m := by rcases hm with ⟨r, rfl⟩; omega
  let η' : ℝ := min η 1
  have hη' : 0 < η' := lt_min hη zero_lt_one
  let K₀ : ℕ := ⌈6 / η'⌉₊
  have hK₀_pos : 1 ≤ K₀ := Nat.ceil_pos.mpr (by positivity)
  let ε : ℝ := η' / (12 * (K₀ : ℝ) * (m : ℝ) * (k : ℝ))
  have hε : 0 < ε := by positivity
  let δ : ℝ := 1 / (4 * (m : ℝ) * (k : ℝ))
  have hδ : 0 < δ := by positivity
  let C : ℝ := 6 / (δ * ε * η')
  have hC : 0 < C := by positivity
  let p₁ : ℝ := min (1 / 2) (ε / (m : ℝ))
  let p₂ : ℝ := min (δ / (2 * (4 * (h : ℝ) + 2 + (K₀ : ℝ)))) ((ε * η' / (3 * (m : ℝ))) ^ 2)
  let p₀ : ℝ := min p₁ p₂
  have hp₀ : 0 < p₀ := lt_min (lt_min (by norm_num) (by positivity))
    (lt_min (by positivity) (by positivity))
  refine ⟨ε, hε, C, hC, p₀, hp₀, fun z {p q} hp hpp₀ hpq hqC ↦ ?_⟩
  have hp_half : p ≤ 1 / 2 := (hpp₀.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hp_epsm : p ≤ ε / (m : ℝ) := (hpp₀.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hp_wid : p ≤ δ / (2 * (4 * (h : ℝ) + 2 + (K₀ : ℝ))) :=
    (hpp₀.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hp_s3 : p ≤ (ε * η' / (3 * (m : ℝ))) ^ 2 :=
    (hpp₀.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hpinv_ge_two : (2 : ℝ) ≤ p⁻¹ := by rw [le_inv_comm₀ (by norm_num) hp]; linarith
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log p⁻¹ :=
    half_le_log_two.trans (Real.log_le_log zero_lt_two hpinv_ge_two)
  have hlog_pos : 0 < Real.log (1 / p) := by rw [one_div]; linarith
  have hq0 : 0 ≤ q := le_trans (div_nonneg (by positivity) hlog_pos.le) hqC
  let T := ⌈ε / ((m : ℝ) * p)⌉₊
  have hN2_eq : blockHeight m ε p / 2 = m * T := blockHeight_div_two m ε p
  have hep_ge_m : (m : ℝ) ≤ ε * p⁻¹ := by
    have hpm : p * (m : ℝ) ≤ ε := (le_div_iff₀ hm_pos).mp hp_epsm
    calc (m : ℝ) = (p * (m : ℝ)) * p⁻¹ := by field_simp [hp.ne']
      _ ≤ ε * p⁻¹ := mul_le_mul_of_nonneg_right hpm (inv_nonneg.mpr hp.le)
  have hL_ge : 4 * (h : ℝ) + 2 + (K₀ : ℝ) ≤ δ * p⁻¹ * Real.log p⁻¹ := by
    have h1 : 2 * (4 * (h : ℝ) + 2 + (K₀ : ℝ)) ≤ δ * p⁻¹ := by
      have hpw : p * (2 * (4 * (h : ℝ) + 2 + (K₀ : ℝ))) ≤ δ :=
        (le_div_iff₀ (by positivity)).mp hp_wid
      calc 2 * (4 * (h : ℝ) + 2 + (K₀ : ℝ))
          = (p * (2 * (4 * (h : ℝ) + 2 + (K₀ : ℝ)))) * p⁻¹ := by field_simp [hp.ne']
        _ ≤ δ * p⁻¹ := mul_le_mul_of_nonneg_right hpw (inv_nonneg.mpr hp.le)
    nlinarith
  have hM_real_gt : δ * p⁻¹ * Real.log p⁻¹ - 1 < (blockWidth δ p : ℝ) :=
    Nat.sub_one_lt_floor _
  have hM_ge_nat : 4 * h + 2 + K₀ ≤ blockWidth δ p := by
    have : ((4 * h + 2 + K₀ : ℕ) : ℝ) < (blockWidth δ p : ℝ) + 1 := by push_cast; linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hWH_pos : 1 ≤ horizProtWidth k δ p := by
    rw [horizProtWidth_def]; exact Nat.mul_pos (by omega) (by omega)
  have hHV_pos : 1 ≤ vertProtHeight k ε p := by
    rw [vertProtHeight_def]; exact Nat.mul_pos (by omega) (Nat.ceil_pos.mpr (by positivity))
  have hN2_le_HV : blockHeight m ε p / 2 ≤ vertProtHeight k ε p := by
    have h1 : (T : ℝ) < ε / ((m : ℝ) * p) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : ((blockHeight m ε p / 2 : ℕ) : ℝ) < 2 * (ε * p⁻¹) := by
      rw [hN2_eq, Nat.cast_mul]
      have hmul : (m : ℝ) * (ε / ((m : ℝ) * p) + 1) = ε * p⁻¹ + (m : ℝ) := by
        field_simp [hm_pos.ne', hp.ne']
      have := mul_lt_mul_of_pos_left h1 hm_pos
      linarith [hep_ge_m]
    have h3 : 2 * (ε * p⁻¹) ≤ (vertProtHeight k ε p : ℝ) := by
      have hc : ε * p⁻¹ ≤ (⌈ε * p⁻¹⌉₊ : ℝ) := Nat.le_ceil _
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      rw [vertProtHeight_def, Nat.cast_mul]
      nlinarith
    exact Nat.cast_le.mp (le_of_lt (lt_of_lt_of_le h2 h3))
  let U := upperInnerHalf m ε δ p z
  let E12 := eventE12 m k ε δ p z
  let E3 : Set ((ℤ × ℤ) → SiteState) :=
    {ξ | ∃ j ∈ Finset.range T,
      ∀ u ∈ horizProtRect m k δ p z ((blockHeight m ε p : ℤ) * z.2 + (m : ℤ) * j),
        ξ u ≠ .occupied}
  have hsub_safe : E12 ∩ E3 ⊆ {ξ | IsSafeBlock m k ε δ p z ξ} := by
    rintro ξ ⟨⟨x, hxU, hxc, hxV⟩, ⟨j, hjT, hjW⟩⟩
    rw [upperInnerHalf, mem_rectFinset_iff] at hxU
    have hjlt : j < T := Finset.mem_range.mp hjT
    have hN2_two : 2 * (blockHeight m ε p / 2) = blockHeight m ε p :=
      two_mul_blockHeight_div_two m ε p
    have hm_nonneg : (0 : ℤ) ≤ (m : ℤ) * (j : ℤ) := by positivity
    have hm_top : (m : ℤ) * (j : ℤ) + (m : ℤ) ≤ (blockHeight m ε p / 2 : ℕ) := by
      rw [hN2_eq]; push_cast; nlinarith
    refine ⟨x, (blockHeight m ε p : ℤ) * z.2 + (m : ℤ) * j, ?_⟩
    refine ⟨?_, hxc, ⟨hm1, hHV_pos⟩, ⟨?_, ?_⟩, ?_, hxV, hWH_pos, ⟨?_, ?_⟩, hjW⟩
    · rw [blockUpperHalf_def, mem_rectFinset_iff]; omega
    · change (blockWidth δ p : ℤ) * z.1 ≤ x.1 - (h : ℤ); omega
    · change x.1 - (h : ℤ) + (m : ℤ) ≤ (blockWidth δ p : ℤ) * z.1 + (blockWidth δ p : ℤ); omega
    · omega
    · omega
    · omega
  have hE12_meas : MeasurableSet E12 := by
    have heq : E12 = ⋃ x ∈ U, ({ξ | ξ x = .closed} ∩
        ⋂ u ∈ vertProtRect m k ε p z x, {ξ | ξ u ≠ .occupied}) := by
      ext ξ
      simp only [E12, eventE12, U, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_iInter, exists_prop]
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun x _ ↦
      ((measurableSet_singleton _).preimage (measurable_pi_apply x)).inter
        (Finset.measurableSet_biInter _ fun u _ ↦
          (measurableSet_singleton _).compl.preimage (measurable_pi_apply u))
  have hE3_meas : MeasurableSet E3 := by
    have heq : E3 = ⋃ j ∈ Finset.range T,
        ⋂ u ∈ horizProtRect m k δ p z ((blockHeight m ε p : ℤ) * z.2 + (m : ℤ) * j),
          {ξ | ξ u ≠ .occupied} := by
      ext ξ
      simp only [E3, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop]
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun j _ ↦
      Finset.measurableSet_biInter _ fun u _ ↦
        (measurableSet_singleton _).compl.preimage (measurable_pi_apply u)
  have hE12_compl : (pollutedMeasure p q).real E12ᶜ ≤ 2 * η' / 3 := by
    by_cases hqhalf : q ≤ 1 / 2
    · exact measureReal_e12_compl_le_small_q hm1 hk hη' hp hq0 hpq hqhalf hp_half z
        hqC hp_epsm hM_ge_nat
    · exact measureReal_e12_compl_le_large_q hm1 hk hη' hp hq0 hpq (lt_of_not_ge hqhalf) z
        hp_epsm hM_ge_nat
  have hE3_compl : (pollutedMeasure p q).real E3ᶜ ≤ η' / 3 :=
    measureReal_s3_compl_le hm1 hk hε hη' hp hp_half hq0 hpq hp_s3 z
  have hprob_inter : 1 - η' ≤ (pollutedMeasure p q).real (E12 ∩ E3) := by
    have hcompl_union : (E12 ∩ E3)ᶜ = E12ᶜ ∪ E3ᶜ := Set.compl_inter E12 E3
    have hc := probReal_compl_eq_one_sub (hE12_meas.inter hE3_meas) (μ := pollutedMeasure p q)
    have hub : (pollutedMeasure p q).real (E12 ∩ E3)ᶜ ≤ η' := by
      rw [hcompl_union]
      calc (pollutedMeasure p q).real (E12ᶜ ∪ E3ᶜ)
          ≤ (pollutedMeasure p q).real E12ᶜ + (pollutedMeasure p q).real E3ᶜ :=
            measureReal_union_le _ _
        _ ≤ 2 * η' / 3 + η' / 3 := add_le_add hE12_compl hE3_compl
        _ = η' := by ring
    linarith
  have hη'_le : η' ≤ η := min_le_left _ _
  have hsub_prob : (pollutedMeasure p q).real (E12 ∩ E3) ≤
      (pollutedMeasure p q).real {ξ | IsSafeBlock m k ε δ p z ξ} :=
    measureReal_mono hsub_safe (measure_ne_top _ _)
  linarith

/-- **Lemma 2.1 (`\label{lemma:protection}`, `main.tex:348-385`)**: for any odd $m \ge 1$,
$k \ge 2$, and $\eta > 0$, there exist $\varepsilon > 0$, $\delta > 0$, $C > 0$, and $p_0 > 0$
such that for every block index $z \in \mathbb{Z}^2$ and all parameters $p, q$ with
$0 < p \le p_0$, $p + q \le 1$, and $q \ge C p^2 / \log(1 / p)$, block $R_z$ is safe with
probability at least $1 - \eta$. -/
theorem prob_isSafeBlock_ge {m k : ℕ} (hm : Odd m) (hk : 2 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∃ δ > 0, ∃ C > 0, ∃ p₀ > 0,
      ∀ (z : ℤ × ℤ) {p q : ℝ},
        0 < p → p ≤ p₀ → p + q ≤ 1 → C * p ^ 2 / Real.log (1 / p) ≤ q →
        1 - η ≤ (pollutedMeasure p q).real {ξ | IsSafeBlock m k ε δ p z ξ} := by
  obtain ⟨ε, hε, C, hC, p₀, hp₀, h⟩ := prob_isSafeBlock_ge_with_delta hm hk hη
  have hδ : 0 < 1 / (4 * (m : ℝ) * (k : ℝ)) := by
    have hm1 : 0 < (m : ℝ) := Nat.cast_pos.mpr hm.pos
    have hk1 : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  exact ⟨ε, hε, 1 / (4 * (m : ℝ) * (k : ℝ)), hδ, C, hC, p₀, hp₀, h⟩

end Papers.arxiv_2503_15746
