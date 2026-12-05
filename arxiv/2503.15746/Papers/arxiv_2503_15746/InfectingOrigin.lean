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
# Polluted Modified Bootstrap Percolation: Eliminating Closed Sites and Good-Box Infection Spread

This module formalizes the deterministic core of Section 3 (`main.tex:522-693`):
- Elimination of surrounded closed sites (`mbpFinal_eq_off_of_neighbors_eventuallyOccupied`,
  `main.tex:530-536`): two configurations agreeing off $x$ that both eventually infect all four
  lattice neighbors of $x$ reach identical final states off $x$.
- Outside boundary intervals of square boxes (`LatticeSide`, `outsideBoundaryInterval`,
  `boxOutsideBoundaryInterval`, `outsideBoundaryInterval_subset_adj_goodBox_and_ne_closed`,
  `main.tex:611-612`).
- Infection spread across a good box (`eventuallyOccupied_of_isGoodSquare` and
  `eventuallyOccupied_of_isGoodBox`, `main.tex:614-692`): if one outside boundary interval of a
  good box becomes completely occupied, then every non-closed site of the box becomes occupied.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2503_15746

open Combinatorics.Grid

/-! ### Elimination of surrounded sites (`main.tex:530-536`) -/

private lemma not_mem_gridNeighbors_of_coord_eq {x y : ℤ × ℤ} (hy : y ∉ gridNeighbors x) :
    (y.1 - 1, y.2) ≠ x ∧ (y.1 + 1, y.2) ≠ x ∧ (y.1, y.2 - 1) ≠ x ∧ (y.1, y.2 + 1) ≠ x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> apply hy <;> rw [mem_gridNeighbors_iff]
  · rcases Prod.mk.inj h with ⟨h1, h2⟩; left; exact Prod.ext (by omega) (by omega)
  · rcases Prod.mk.inj h with ⟨h1, h2⟩; right; left; exact Prod.ext (by omega) (by omega)
  · rcases Prod.mk.inj h with ⟨h1, h2⟩; right; right; left; exact Prod.ext (by omega) (by omega)
  · rcases Prod.mk.inj h with ⟨h1, h2⟩; right; right; right; exact Prod.ext (by omega) (by omega)

private lemma mbpIter_update_occupied_eq_off {x : ℤ × ℤ} {ζ : (ℤ × ℤ) → SiteState}
    (hocc : ∀ u ∈ gridNeighbors x, ζ u = .occupied) :
    ∀ k : ℕ, ∀ y ≠ x, mbpIter k (Function.update ζ x .occupied) y = mbpIter k ζ y := by
  intro k
  induction k with
  | zero =>
    intro y hy
    simp [Function.update_of_ne hy]
  | succ k ih =>
    intro y hy
    by_cases hmem : y ∈ gridNeighbors x
    · have hζy : mbpIter 0 ζ y = .occupied := by simpa using hocc y hmem
      have hζ'y : mbpIter 0 (Function.update ζ x .occupied) y = .occupied := by
        simpa [Function.update_of_ne hy] using hocc y hmem
      rw [mbpIter_eq_occupied_of_le (Nat.zero_le (k + 1)) hζ'y,
        mbpIter_eq_occupied_of_le (Nat.zero_le (k + 1)) hζy]
    · obtain ⟨hW, hE, hS, hN⟩ := not_mem_gridNeighbors_of_coord_eq hmem
      rw [mbpIter_succ, mbpIter_succ]
      refine mbpStep_congr (ih y hy) ?_
      simp [hasHorizOccupied_iff, hasVertOccupied_iff, ih _ hW, ih _ hE, ih _ hS, ih _ hN]

private lemma eventuallyOccupied_off_of_neighbors {x : ℤ × ℤ} {ξ₁ ξ₂ : (ℤ × ℤ) → SiteState}
    (hoff : ∀ y ≠ x, ξ₁ y = ξ₂ y) (h2 : ∀ u ∈ gridNeighbors x, EventuallyOccupied ξ₂ u) :
    ∀ y ≠ x, EventuallyOccupied ξ₁ y → EventuallyOccupied ξ₂ y := by
  obtain ⟨T, hT⟩ := exists_mbpIter_eq_mbpFinal_on_finset ξ₂ (gridNeighbors x)
  let ζ := mbpIter T ξ₂
  have hζ_nb : ∀ u ∈ gridNeighbors x, ζ u = .occupied := fun u hu ↦
    (hT T le_rfl u hu).trans (mbpFinal_eq_occupied_iff.mpr (h2 u hu))
  have hle : ξ₁ ≤ Function.update ζ x .occupied := by
    intro y
    by_cases hy : y = x
    · subst hy; simp
    · rw [Function.update_of_ne hy, hoff y hy]
      simpa [ζ] using mbpIter_mono_nat ξ₂ (Nat.zero_le T) y
  intro y hy hocc₁
  have hocc' : EventuallyOccupied (Function.update ζ x .occupied) y := hocc₁.mono hle
  rw [eventuallyOccupied_iff] at hocc'
  rcases hocc' with ⟨k, hk⟩
  rw [mbpIter_update_occupied_eq_off hζ_nb k y hy] at hk
  have hoccζ : EventuallyOccupied ζ y := eventuallyOccupied_iff.mpr ⟨k, hk⟩
  rw [← mbpFinal_eq_occupied_iff, show ζ = mbpIter T ξ₂ from rfl, mbpFinal_mbpIter,
    mbpFinal_eq_occupied_iff] at hoccζ
  exact hoccζ

/-- If two initial configurations on $\mathbb{Z}^2$ agree off $x$ and both eventually occupy all
four nearest neighbors of $x$, then their final configurations also agree off $x$
(`main.tex:530-532`). -/
theorem mbpFinal_eq_off_of_neighbors_eventuallyOccupied {x : ℤ × ℤ}
    {ξ₁ ξ₂ : (ℤ × ℤ) → SiteState}
    (hoff : ∀ y ≠ x, ξ₁ y = ξ₂ y)
    (h1 : ∀ u ∈ gridNeighbors x, EventuallyOccupied ξ₁ u)
    (h2 : ∀ u ∈ gridNeighbors x, EventuallyOccupied ξ₂ u) :
    ∀ y ≠ x, mbpFinal ξ₁ y = mbpFinal ξ₂ y := by
  intro y hy
  have hxy : ξ₁ y = ξ₂ y := hoff y hy
  have hev : EventuallyOccupied ξ₁ y ↔ EventuallyOccupied ξ₂ y :=
    ⟨eventuallyOccupied_off_of_neighbors hoff h2 y hy,
      eventuallyOccupied_off_of_neighbors (fun z hz ↦ (hoff z hz).symm) h1 y hy⟩
  rcases hs : mbpFinal ξ₂ y with _ | _ | _
  · rw [mbpFinal_eq_closed_iff] at hs ⊢; exact hxy.trans hs
  · rw [mbpFinal_eq_openSite_iff] at hs ⊢
    exact ⟨fun hc ↦ hs.1 (hxy.symm.trans hc), hev.not.mpr hs.2⟩
  · rw [mbpFinal_eq_occupied_iff] at hs ⊢; exact hev.mpr hs

/-! ### Outside boundary intervals of square boxes (`main.tex:611-612`) -/

/-- One of the four axis-aligned boundary sides of a discrete square in $\mathbb{Z}^2$
(`main.tex:611-612`). -/
inductive LatticeSide : Type
  | bottom : LatticeSide
  | top : LatticeSide
  | left : LatticeSide
  | right : LatticeSide
  deriving DecidableEq, Repr

/-- Finite enumeration of `LatticeSide`. -/
instance instFintypeLatticeSide : Fintype LatticeSide where
  elems := {.bottom, .top, .left, .right}
  complete := fun s ↦ by cases s <;> simp

/-- Outside boundary interval adjacent to a given side of the $N \times N$ square
`rectFinset x₀ y₀ N N` (`main.tex:611-612`). -/
def outsideBoundaryInterval (x₀ y₀ : ℤ) (N : ℕ) : LatticeSide → Finset (ℤ × ℤ)
  | .bottom => rectFinset x₀ (y₀ - 1) N 1
  | .top => rectFinset x₀ (y₀ + (N : ℤ)) N 1
  | .left => rectFinset (x₀ - 1) y₀ 1 N
  | .right => rectFinset (x₀ + (N : ℤ)) y₀ 1 N

lemma outsideBoundaryInterval_def (x₀ y₀ : ℤ) (N : ℕ) (side : LatticeSide) :
    outsideBoundaryInterval x₀ y₀ N side = match side with
      | .bottom => rectFinset x₀ (y₀ - 1) N 1
      | .top => rectFinset x₀ (y₀ + (N : ℤ)) N 1
      | .left => rectFinset (x₀ - 1) y₀ 1 N
      | .right => rectFinset (x₀ + (N : ℤ)) y₀ 1 N := by rfl

@[simp] lemma outsideBoundaryInterval_bottom (x₀ y₀ : ℤ) (N : ℕ) :
    outsideBoundaryInterval x₀ y₀ N .bottom = rectFinset x₀ (y₀ - 1) N 1 := by rfl

@[simp] lemma outsideBoundaryInterval_top (x₀ y₀ : ℤ) (N : ℕ) :
    outsideBoundaryInterval x₀ y₀ N .top = rectFinset x₀ (y₀ + (N : ℤ)) N 1 := by rfl

@[simp] lemma outsideBoundaryInterval_left (x₀ y₀ : ℤ) (N : ℕ) :
    outsideBoundaryInterval x₀ y₀ N .left = rectFinset (x₀ - 1) y₀ 1 N := by rfl

@[simp] lemma outsideBoundaryInterval_right (x₀ y₀ : ℤ) (N : ℕ) :
    outsideBoundaryInterval x₀ y₀ N .right = rectFinset (x₀ + (N : ℤ)) y₀ 1 N := by rfl

/-- Outside boundary interval of the good-box partition square `goodBox n p z`
(`main.tex:540`, `611-612`). -/
noncomputable def boxOutsideBoundaryInterval (n p : ℝ) (z : ℤ × ℤ)
    (side : LatticeSide) : Finset (ℤ × ℤ) :=
  outsideBoundaryInterval ((goodBoxSide n p : ℤ) * z.1) ((goodBoxSide n p : ℤ) * z.2)
    (goodBoxSide n p) side

lemma boxOutsideBoundaryInterval_def (n p : ℝ) (z : ℤ × ℤ) (side : LatticeSide) :
    boxOutsideBoundaryInterval n p z side =
      outsideBoundaryInterval ((goodBoxSide n p : ℤ) * z.1) ((goodBoxSide n p : ℤ) * z.2)
        (goodBoxSide n p) side := by rfl

/-- For adjacent lattice indices $z, z'$ with $B_{z'}$ good and $1 \le N$, the outside boundary
interval of $B_z$ facing $B_{z'}$ is contained in $B_{z'}$ and contains no closed sites. -/
theorem outsideBoundaryInterval_subset_adj_goodBox_and_ne_closed {n p : ℝ} {z z' : ℤ × ℤ}
    {ξ : (ℤ × ℤ) → SiteState} (hadj : gridGraphZ2.Adj z z') (hgood : IsGoodBox n p z' ξ)
    (hN : 1 ≤ goodBoxSide n p) :
    ∃ side : LatticeSide,
      boxOutsideBoundaryInterval n p z side ⊆ goodBox n p z' ∧
      ∀ u ∈ boxOutsideBoundaryInterval n p z side, ξ u ≠ .closed := by
  have hg5 := (isGoodBox_iff n p z' ξ).mp hgood |>.g5
  rw [gridGraphZ2_adj_iff] at hadj
  rcases hadj with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
  · have hmul : (goodBoxSide n p : ℤ) * z.2 =
        (goodBoxSide n p : ℤ) * z'.2 + (goodBoxSide n p : ℤ) := by rw [hy]; ring
    have hsub : boxOutsideBoundaryInterval n p z .bottom ⊆ goodBox n p z' := fun u hu ↦ by
      rw [boxOutsideBoundaryInterval_def, outsideBoundaryInterval_bottom, mem_rectFinset_iff] at hu
      rw [goodBox_def, mem_rectFinset_iff, ← hx]; omega
    refine ⟨.bottom, hsub, fun u hu hc ↦ ?_⟩
    have hb := hg5 u (by simpa only [goodBox_def] using hsub hu) hc
    rw [boxOutsideBoundaryInterval_def, outsideBoundaryInterval_bottom, mem_rectFinset_iff] at hu
    omega
  · have hmul : (goodBoxSide n p : ℤ) * z'.2 =
        (goodBoxSide n p : ℤ) * z.2 + (goodBoxSide n p : ℤ) := by
      have : z'.2 = z.2 + 1 := by omega
      rw [this]; ring
    have hsub : boxOutsideBoundaryInterval n p z .top ⊆ goodBox n p z' := fun u hu ↦ by
      rw [boxOutsideBoundaryInterval_def, outsideBoundaryInterval_top, mem_rectFinset_iff] at hu
      rw [goodBox_def, mem_rectFinset_iff, ← hx]; omega
    refine ⟨.top, hsub, fun u hu hc ↦ ?_⟩
    have hb := hg5 u (by simpa only [goodBox_def] using hsub hu) hc
    rw [boxOutsideBoundaryInterval_def, outsideBoundaryInterval_top, mem_rectFinset_iff] at hu
    omega
  · have hmul : (goodBoxSide n p : ℤ) * z.1 =
        (goodBoxSide n p : ℤ) * z'.1 + (goodBoxSide n p : ℤ) := by rw [hx]; ring
    have hsub : boxOutsideBoundaryInterval n p z .left ⊆ goodBox n p z' := fun u hu ↦ by
      rw [boxOutsideBoundaryInterval_def, outsideBoundaryInterval_left, mem_rectFinset_iff] at hu
      rw [goodBox_def, mem_rectFinset_iff, ← hy]; omega
    refine ⟨.left, hsub, fun u hu hc ↦ ?_⟩
    have hb := hg5 u (by simpa only [goodBox_def] using hsub hu) hc
    rw [boxOutsideBoundaryInterval_def, outsideBoundaryInterval_left, mem_rectFinset_iff] at hu
    omega
  · have hmul : (goodBoxSide n p : ℤ) * z'.1 =
        (goodBoxSide n p : ℤ) * z.1 + (goodBoxSide n p : ℤ) := by
      have : z'.1 = z.1 + 1 := by omega
      rw [this]; ring
    have hsub : boxOutsideBoundaryInterval n p z .right ⊆ goodBox n p z' := fun u hu ↦ by
      rw [boxOutsideBoundaryInterval_def, outsideBoundaryInterval_right, mem_rectFinset_iff] at hu
      rw [goodBox_def, mem_rectFinset_iff, ← hy]; omega
    refine ⟨.right, hsub, fun u hu hc ↦ ?_⟩
    have hb := hg5 u (by simpa only [goodBox_def] using hsub hu) hc
    rw [boxOutsideBoundaryInterval_def, outsideBoundaryInterval_right, mem_rectFinset_iff] at hu
    omega

/-! ### Arithmetic, pigeonhole, and symmetry helpers for good squares -/

private lemma goodSquare_param_bounds {n p : ℝ} (hn : 12 ≤ n) (hnp : n ≤ Real.log p⁻¹)
    (hp0 : 0 < p) (hphalf : p ≤ 1 / 2) :
    1 ≤ goodRadius n p ∧
    1 ≤ goodIntervalLen p ∧
    (⌊n / 4⌋₊ + 1) * goodRadius n p ≤ goodStripHeight n p ∧
    (⌊n / 4⌋₊ + 1) * goodIntervalLen p ≤ goodBoxSide n p ∧
    goodStripHeight n p ≤ goodBoxSide n p := by
  have hpinv2 : (2 : ℝ) ≤ p⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hp0]; norm_num; exact hphalf
  have hlog : 12 ≤ Real.log p⁻¹ := hn.trans hnp
  have hk_le : (⌊n / 4⌋₊ : ℝ) + 1 ≤ n / 3 := by
    have hf : (⌊n / 4⌋₊ : ℝ) ≤ n / 4 := Nat.floor_le (by linarith)
    linarith
  have hr1 : 1 ≤ goodRadius n p := by
    rw [goodRadius_def, Nat.one_le_iff_ne_zero]
    exact Nat.ceil_pos.mpr (div_pos (by linarith) hp0) |>.ne'
  have hL31 : 1 ≤ goodIntervalLen p := by
    rw [goodIntervalLen_def]
    exact Nat.le_floor (by push_cast; nlinarith)
  have hH1 : (⌊n / 4⌋₊ + 1) * goodRadius n p ≤ goodStripHeight n p := by
    rw [goodStripHeight_def]
    refine Nat.le_floor ?_
    rw [goodRadius_def]
    have hnn : 0 ≤ n / p := div_nonneg (by linarith) hp0.le
    have hceil : (⌈n / p⌉₊ : ℝ) ≤ n * p⁻¹ + 1 := by
      have := (Nat.ceil_lt_add_one hnn).le
      rwa [div_eq_mul_inv] at this
    have hnp1 : n * p⁻¹ + 1 ≤ 2 * n * p⁻¹ := by nlinarith
    have hmul : ((⌊n / 4⌋₊ : ℝ) + 1) * (⌈n / p⌉₊ : ℝ) ≤ (n / 3) * (2 * n * p⁻¹) :=
      mul_le_mul hk_le (hceil.trans hnp1) (by positivity) (by linarith)
    push_cast
    nlinarith
  have hN : (⌊n / 4⌋₊ + 1) * goodIntervalLen p ≤ goodBoxSide n p := by
    rw [goodBoxSide_def]
    refine Nat.le_floor ?_
    rw [goodIntervalLen_def]
    have hf : (⌊3 * p⁻¹ * Real.log p⁻¹⌋₊ : ℝ) ≤ 3 * p⁻¹ * Real.log p⁻¹ :=
      Nat.floor_le (by positivity)
    have hmul : ((⌊n / 4⌋₊ : ℝ) + 1) * (⌊3 * p⁻¹ * Real.log p⁻¹⌋₊ : ℝ) ≤
        (n / 3) * (3 * p⁻¹ * Real.log p⁻¹) :=
      mul_le_mul hk_le hf (by positivity) (by linarith)
    push_cast
    nlinarith
  have hH1N : goodStripHeight n p ≤ goodBoxSide n p := by
    rw [goodStripHeight_def, goodBoxSide_def]
    refine Nat.floor_mono ?_
    have : n * p⁻¹ * n ≤ n * p⁻¹ * Real.log p⁻¹ :=
      mul_le_mul_of_nonneg_left hnp (by positivity)
    nlinarith
  exact ⟨hr1, hL31, hH1, hN, hH1N⟩

private lemma exists_disjoint_block_of_card_le {k : ℕ} {F : Finset (ℤ × ℤ)} (hF : F.card ≤ k)
    (B : ℕ → Finset (ℤ × ℤ))
    (hdisj : (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint B) :
    ∃ i ∈ Finset.range (k + 1), ∀ u ∈ B i, u ∉ F := by
  by_contra h
  push Not at h
  have h1 : ∀ i ∈ Finset.range (k + 1), 1 ≤ (B i ∩ F).card := fun i hi ↦
    Finset.card_pos.mpr ⟨(h i hi).choose,
      Finset.mem_inter.mpr ⟨(h i hi).choose_spec.1, (h i hi).choose_spec.2⟩⟩
  have hdisj' : (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint (fun i ↦ B i ∩ F) :=
    fun i hi j hj hij ↦ (hdisj hi hj hij).mono Finset.inter_subset_left Finset.inter_subset_left
  have hsub : (Finset.range (k + 1)).biUnion (fun i ↦ B i ∩ F) ⊆ F := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨_, _, huF⟩
    exact (Finset.mem_inter.mp huF).2
  have hcard : k + 1 ≤ F.card := by
    calc k + 1 = ∑ _ ∈ Finset.range (k + 1), 1 := by simp
      _ ≤ ∑ i ∈ Finset.range (k + 1), (B i ∩ F).card := Finset.sum_le_sum h1
      _ = ((Finset.range (k + 1)).biUnion (fun i ↦ B i ∩ F)).card :=
        (Finset.card_biUnion hdisj').symm
      _ ≤ F.card := Finset.card_le_card hsub
  omega

private lemma isGoodSquare_update_occupied {n p : ℝ} {x₀ y₀ : ℤ} {ξ : (ℤ × ℤ) → SiteState}
    (hgood : IsGoodSquare n p x₀ y₀ ξ) (xStar : ℤ × ℤ) :
    IsGoodSquare n p x₀ y₀ (Function.update ξ xStar .occupied) := by
  let ξ' := Function.update ξ xStar .occupied
  have hcl : ∀ u, ξ' u = .closed → ξ u = .closed := by
    intro u hu
    by_cases hux : u = xStar
    · subst hux; simp [ξ'] at hu
    · simpa [ξ', Function.update_of_ne hux] using hu
  have hocc : ∀ u, ξ u = .occupied → ξ' u = .occupied := by
    intro u hu
    by_cases hux : u = xStar
    · subst hux; simp [ξ']
    · simpa [ξ', Function.update_of_ne hux] using hu
  refine ⟨fun u hu v hv huv hcu hcv ↦ hgood.g1 u hu v hv huv (hcl u hcu) (hcl v hcv),
    fun x hx hcx ↦ ?_, fun hL ↦ ?_, fun hN hH1 ↦ ?_,
    fun x hx hcx ↦ hgood.g5 x hx (hcl x hcx),
    fun u hu v hv hcu hcv hxy ↦ hgood.g6 u hu v hv (hcl u hcu) (hcl v hcv) hxy⟩
  · obtain ⟨⟨dE, hdE, hmE, hoE⟩, ⟨dW, hdW, hmW, hoW⟩, ⟨dN, hdN, hmN, hoN⟩, ⟨dS, hdS, hmS, hoS⟩⟩ :=
      hgood.g2 x hx (hcl x hcx)
    exact ⟨⟨dE, hdE, hmE, hocc _ hoE⟩, ⟨dW, hdW, hmW, hocc _ hoW⟩,
      ⟨dN, hdN, hmN, hocc _ hoN⟩, ⟨dS, hdS, hmS, hocc _ hoS⟩⟩
  · obtain ⟨hH, hV⟩ := hgood.g3 hL
    exact ⟨fun x y hsub ↦ let ⟨u, hu, ho⟩ := hH x y hsub; ⟨u, hu, hocc u ho⟩,
      fun x y hsub ↦ let ⟨u, hu, ho⟩ := hV x y hsub; ⟨u, hu, hocc u ho⟩⟩
  · obtain ⟨hH, hV⟩ := hgood.g4 hN hH1
    refine ⟨fun x y hsub ↦ le_trans ?_ (hH x y hsub), fun x y hsub ↦ le_trans ?_ (hV x y hsub)⟩ <;>
      exact_mod_cast Finset.card_le_card fun u hu ↦ by
        rw [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, hcl u hu.2⟩

private lemma isGoodSquare_comp_swap {n p : ℝ} {x₀ y₀ : ℤ} {ξ : (ℤ × ℤ) → SiteState}
    (hgood : IsGoodSquare n p x₀ y₀ ξ) :
    IsGoodSquare n p y₀ x₀ (ξ ∘ Prod.swap) := by
  have hsw : ∀ {a b : ℤ} {W H : ℕ} {z : ℤ × ℤ},
      z ∈ rectFinset b a H W ↔ z.swap ∈ rectFinset a b W H := by
    intro a b W H z; simp [mem_rectFinset_iff, and_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv huv hcu hcv
    have h := hgood.g1 u.swap (hsw.mp hu) v.swap (hsw.mp hv)
      (fun heq ↦ huv (Prod.swap_injective heq)) hcu hcv
    rw [lInfDistZ2_def] at h ⊢; dsimp at h; omega
  · intro x hx hcx
    obtain ⟨⟨dE, hdE, hmE, hoE⟩, ⟨dW, hdW, hmW, hoW⟩, ⟨dN, hdN, hmN, hoN⟩, ⟨dS, hdS, hmS, hoS⟩⟩ :=
      hgood.g2 x.swap (hsw.mp hx) hcx
    exact ⟨⟨dN, hdN, hsw.mpr hmN, hoN⟩, ⟨dS, hdS, hsw.mpr hmS, hoS⟩,
      ⟨dE, hdE, hsw.mpr hmE, hoE⟩, ⟨dW, hdW, hsw.mpr hmW, hoW⟩⟩
  · intro hL
    obtain ⟨hH, hV⟩ := hgood.g3 hL
    refine ⟨fun x y hsub ↦ ?_, fun x y hsub ↦ ?_⟩
    · obtain ⟨u, hu, ho⟩ := hV y x fun z hz ↦ by
        have := hsub (hsw.mp hz); rw [mem_rectFinset_iff] at this ⊢; exact ⟨this.2, this.1⟩
      exact ⟨u.swap, hsw.mpr hu, ho⟩
    · obtain ⟨u, hu, ho⟩ := hH y x fun z hz ↦ by
        have := hsub (hsw.mp hz); rw [mem_rectFinset_iff] at this ⊢; exact ⟨this.2, this.1⟩
      exact ⟨u.swap, hsw.mpr hu, ho⟩
  · intro hN hH1
    obtain ⟨hH, hV⟩ := hgood.g4 hN hH1
    have hbij : ∀ (x y : ℤ) (W H : ℕ),
        ((rectFinset x y W H).filter fun u ↦ (ξ ∘ Prod.swap) u = .closed).card =
        ((rectFinset y x H W).filter fun u ↦ ξ u = .closed).card := fun x y W H ↦
      Finset.card_bij (fun u _ ↦ u.swap)
        (fun u hu ↦ by rw [Finset.mem_filter] at hu ⊢; exact ⟨hsw.mp hu.1, hu.2⟩)
        (fun _ _ _ _ h ↦ Prod.swap_injective h)
        (fun v hv ↦ ⟨v.swap, by
          rw [Finset.mem_filter, mem_rectFinset_iff] at hv ⊢
          exact ⟨⟨hv.1.2, hv.1.1⟩, hv.2⟩, Prod.swap_swap v⟩)
    refine ⟨fun x y hsub ↦ ?_, fun x y hsub ↦ ?_⟩
    · rw [hbij]
      refine hV y x fun z hz ↦ ?_
      have := hsub (hsw.mp hz); rw [mem_rectFinset_iff] at this ⊢; exact ⟨this.2, this.1⟩
    · rw [hbij]
      refine hH y x fun z hz ↦ ?_
      have := hsub (hsw.mp hz); rw [mem_rectFinset_iff] at this ⊢; exact ⟨this.2, this.1⟩
  · intro x hx hcx
    obtain ⟨hx1, hx2, hy1, hy2⟩ := hgood.g5 x.swap (hsw.mp hx) hcx
    exact ⟨hy1, hy2, hx1, hx2⟩
  · intro u hu v hv hcu hcv hxy
    exact Prod.swap_injective (hgood.g6 u.swap (hsw.mp hu) v.swap (hsw.mp hv) hcu hcv hxy.symm)

private lemma isGoodSquare_comp_negSnd {n p : ℝ} {x₀ y₀ : ℤ} {ξ : (ℤ × ℤ) → SiteState}
    (hgood : IsGoodSquare n p x₀ y₀ ξ) :
    IsGoodSquare n p x₀ (1 - y₀ - (goodBoxSide n p : ℤ)) (fun z ↦ ξ (z.1, -z.2)) := by
  have hny : ∀ {a b : ℤ} {W H : ℕ} {z : ℤ × ℤ},
      z ∈ rectFinset a (1 - b - (H : ℤ)) W H ↔ (z.1, -z.2) ∈ rectFinset a b W H := by
    intro a b W H z; rw [mem_rectFinset_iff, mem_rectFinset_iff]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv huv hcu hcv
    have h := hgood.g1 (u.1, -u.2) (hny.mp hu) (v.1, -v.2) (hny.mp hv)
      (fun heq ↦ huv (Prod.ext (Prod.mk.inj heq).1 (by have := (Prod.mk.inj heq).2; omega)))
      hcu hcv
    rw [lInfDistZ2_def] at h ⊢; dsimp at h; omega
  · intro x hx hcx
    obtain ⟨⟨dE, hdE, hmE, hoE⟩, ⟨dW, hdW, hmW, hoW⟩, ⟨dN, hdN, hmN, hoN⟩, ⟨dS, hdS, hmS, hoS⟩⟩ :=
      hgood.g2 (x.1, -x.2) (hny.mp hx) hcx
    refine ⟨⟨dE, hdE, hny.mpr hmE, hoE⟩, ⟨dW, hdW, hny.mpr hmW, hoW⟩, ?_, ?_⟩
    · have heq : (-x.2 - (dS : ℤ)) = -(x.2 + (dS : ℤ)) := by omega
      exact ⟨dS, hdS, hny.mpr (by simpa [heq] using hmS), by simpa [heq] using hoS⟩
    · have heq : (-x.2 + (dN : ℤ)) = -(x.2 - (dN : ℤ)) := by omega
      exact ⟨dN, hdN, hny.mpr (by simpa [heq] using hmN), by simpa [heq] using hoN⟩
  · intro hL
    obtain ⟨hH, hV⟩ := hgood.g3 hL
    refine ⟨fun x y hsub ↦ ?_, fun x y hsub ↦ ?_⟩
    · obtain ⟨u, hu, ho⟩ := hH x (1 - y - 1) fun z hz ↦ by
        have hz' : (z.1, -z.2) ∈ rectFinset x y (goodIntervalLen p) 1 := by
          rw [mem_rectFinset_iff] at hz ⊢; omega
        have := hsub hz'; rw [mem_rectFinset_iff] at this ⊢; omega
      exact ⟨(u.1, -u.2), by rw [mem_rectFinset_iff] at hu ⊢; omega, by simpa using ho⟩
    · obtain ⟨u, hu, ho⟩ := hV x (1 - y - (goodIntervalLen p : ℤ)) fun z hz ↦ by
        have hz' : (z.1, -z.2) ∈ rectFinset x y 1 (goodIntervalLen p) := by
          rw [mem_rectFinset_iff] at hz ⊢; omega
        have := hsub hz'; rw [mem_rectFinset_iff] at this ⊢; omega
      exact ⟨(u.1, -u.2), by rw [mem_rectFinset_iff] at hu ⊢; omega, by simpa using ho⟩
  · intro hNb hH1
    obtain ⟨hH, hV⟩ := hgood.g4 hNb hH1
    have hbij : ∀ (x y : ℤ) (W H : ℕ),
        ((rectFinset x y W H).filter fun u ↦ ξ (u.1, -u.2) = .closed).card =
        ((rectFinset x (1 - y - (H : ℤ)) W H).filter fun u ↦ ξ u = .closed).card := fun x y W H ↦
      Finset.card_bij (fun u _ ↦ (u.1, -u.2))
        (fun u hu ↦ by
          rw [Finset.mem_filter, mem_rectFinset_iff] at hu ⊢
          exact ⟨by omega, hu.2⟩)
        (fun u₁ _ u₂ _ h ↦ Prod.ext (Prod.mk.inj h).1 (by have := (Prod.mk.inj h).2; omega))
        (fun v hv ↦ ⟨(v.1, -v.2), by
          rw [Finset.mem_filter, mem_rectFinset_iff] at hv ⊢
          exact ⟨by omega, by simpa using hv.2⟩, by simp⟩)
    refine ⟨fun x y hsub ↦ ?_, fun x y hsub ↦ ?_⟩
    · rw [hbij]
      refine hH x _ fun z hz ↦ ?_
      have hz' : (z.1, -z.2) ∈ rectFinset x y (goodBoxSide n p) (goodStripHeight n p) := by
        rw [mem_rectFinset_iff] at hz ⊢; omega
      have := hsub hz'; rw [mem_rectFinset_iff] at this ⊢; omega
    · rw [hbij]
      refine hV x _ fun z hz ↦ ?_
      have hz' : (z.1, -z.2) ∈ rectFinset x y (goodStripHeight n p) (goodBoxSide n p) := by
        rw [mem_rectFinset_iff] at hz ⊢; omega
      have := hsub hz'; rw [mem_rectFinset_iff] at this ⊢; omega
  · intro x hx hcx
    obtain ⟨hx1, hx2, hy1, hy2⟩ := hgood.g5 (x.1, -x.2) (hny.mp hx) hcx
    exact ⟨hx1, hx2, by omega, by omega⟩
  · intro u hu v hv hcu hcv hxy
    have hxy' : (u.1, -u.2).1 = (v.1, -v.2).1 ∨ (u.1, -u.2).2 = (v.1, -v.2).2 := by omega
    have h := hgood.g6 (u.1, -u.2) (hny.mp hu) (v.1, -v.2) (hny.mp hv) hcu hcv hxy'
    exact Prod.ext (Prod.mk.inj h).1 (by have := (Prod.mk.inj h).2; omega)

private lemma isGoodSquare_comp_translate {n p : ℝ} {x₀ y₀ : ℤ} {ξ : (ℤ × ℤ) → SiteState}
    (hgood : IsGoodSquare n p x₀ y₀ ξ) (v : ℤ × ℤ) :
    IsGoodSquare n p (x₀ - v.1) (y₀ - v.2) (fun z ↦ ξ (z + v)) := by
  have htr : ∀ {a b : ℤ} {W H : ℕ} {z : ℤ × ℤ},
      z ∈ rectFinset (a - v.1) (b - v.2) W H ↔ z + v ∈ rectFinset a b W H := by
    intro a b W H z; rw [mem_rectFinset_iff, mem_rectFinset_iff]; dsimp; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu w hw huw hcu hcw
    have h := hgood.g1 (u + v) (htr.mp hu) (w + v) (htr.mp hw)
      (fun heq ↦ huw (add_right_cancel heq)) hcu hcw
    rw [lInfDistZ2_def] at h ⊢; dsimp at h; omega
  · intro x hx hcx
    obtain ⟨⟨dE, hdE, hmE, hoE⟩, ⟨dW, hdW, hmW, hoW⟩, ⟨dN, hdN, hmN, hoN⟩, ⟨dS, hdS, hmS, hoS⟩⟩ :=
      hgood.g2 (x + v) (htr.mp hx) hcx
    have pE : (x.1 + (dE : ℤ), x.2) + v = ((x + v).1 + (dE : ℤ), (x + v).2) :=
      Prod.ext (by dsimp; omega) rfl
    have pW : (x.1 - (dW : ℤ), x.2) + v = ((x + v).1 - (dW : ℤ), (x + v).2) :=
      Prod.ext (by dsimp; omega) rfl
    have pN : (x.1, x.2 + (dN : ℤ)) + v = ((x + v).1, (x + v).2 + (dN : ℤ)) :=
      Prod.ext rfl (by dsimp; omega)
    have pS : (x.1, x.2 - (dS : ℤ)) + v = ((x + v).1, (x + v).2 - (dS : ℤ)) :=
      Prod.ext rfl (by dsimp; omega)
    exact ⟨⟨dE, hdE, htr.mpr (pE.symm ▸ hmE), by rw [pE]; exact hoE⟩,
      ⟨dW, hdW, htr.mpr (pW.symm ▸ hmW), by rw [pW]; exact hoW⟩,
      ⟨dN, hdN, htr.mpr (pN.symm ▸ hmN), by rw [pN]; exact hoN⟩,
      ⟨dS, hdS, htr.mpr (pS.symm ▸ hmS), by rw [pS]; exact hoS⟩⟩
  · intro hL
    obtain ⟨hH, hV⟩ := hgood.g3 hL
    refine ⟨fun x y hsub ↦ ?_, fun x y hsub ↦ ?_⟩
    · obtain ⟨u, hu, ho⟩ := hH (x + v.1) (y + v.2) fun z hz ↦ by
        have hz' : z - v ∈ rectFinset x y (goodIntervalLen p) 1 := by
          rw [mem_rectFinset_iff] at hz ⊢; dsimp; omega
        have := hsub hz'; rw [mem_rectFinset_iff] at this ⊢; dsimp at this; omega
      exact ⟨u - v, by rw [mem_rectFinset_iff] at hu ⊢; dsimp; omega, by simpa using ho⟩
    · obtain ⟨u, hu, ho⟩ := hV (x + v.1) (y + v.2) fun z hz ↦ by
        have hz' : z - v ∈ rectFinset x y 1 (goodIntervalLen p) := by
          rw [mem_rectFinset_iff] at hz ⊢; dsimp; omega
        have := hsub hz'; rw [mem_rectFinset_iff] at this ⊢; dsimp at this; omega
      exact ⟨u - v, by rw [mem_rectFinset_iff] at hu ⊢; dsimp; omega, by simpa using ho⟩
  · intro hNb hH1
    obtain ⟨hH, hV⟩ := hgood.g4 hNb hH1
    have hbij : ∀ (x y : ℤ) (W H : ℕ),
        ((rectFinset x y W H).filter fun u ↦ ξ (u + v) = .closed).card =
        ((rectFinset (x + v.1) (y + v.2) W H).filter fun u ↦ ξ u = .closed).card := fun x y W H ↦
      Finset.card_bij (fun u _ ↦ u + v)
        (fun u hu ↦ by
          rw [Finset.mem_filter, mem_rectFinset_iff] at hu ⊢
          exact ⟨by dsimp; omega, hu.2⟩)
        (fun _ _ _ _ h ↦ add_right_cancel h)
        (fun w hw ↦ ⟨w - v, by
          rw [Finset.mem_filter, mem_rectFinset_iff] at hw ⊢
          exact ⟨by dsimp; omega, by simpa using hw.2⟩, sub_add_cancel w v⟩)
    refine ⟨fun x y hsub ↦ ?_, fun x y hsub ↦ ?_⟩
    · rw [hbij]
      refine hH _ _ fun z hz ↦ ?_
      have hz' : z - v ∈ rectFinset x y (goodBoxSide n p) (goodStripHeight n p) := by
        rw [mem_rectFinset_iff] at hz ⊢; dsimp; omega
      have := hsub hz'; rw [mem_rectFinset_iff] at this ⊢; dsimp at this; omega
    · rw [hbij]
      refine hV _ _ fun z hz ↦ ?_
      have hz' : z - v ∈ rectFinset x y (goodStripHeight n p) (goodBoxSide n p) := by
        rw [mem_rectFinset_iff] at hz ⊢; dsimp; omega
      have := hsub hz'; rw [mem_rectFinset_iff] at this ⊢; dsimp at this; omega
  · intro x hx hcx
    obtain ⟨hx1, hx2, hy1, hy2⟩ := hgood.g5 (x + v) (htr.mp hx) hcx
    dsimp at hx1 hx2 hy1 hy2; exact ⟨by omega, by omega, by omega, by omega⟩
  · intro u hu w hw hcu hcw hxy
    have hxy' : (u + v).1 = (w + v).1 ∨ (u + v).2 = (w + v).2 := by dsimp; omega
    exact add_right_cancel (hgood.g6 (u + v) (htr.mp hu) (w + v) (htr.mp hw) hcu hcw hxy')

private lemma isGoodSquare_comp_reflX {n p : ℝ} {x₀ y₀ : ℤ} {ξ : (ℤ × ℤ) → SiteState}
    (hgood : IsGoodSquare n p x₀ y₀ ξ) :
    IsGoodSquare n p x₀ y₀ (fun z ↦ ξ (2 * x₀ + (goodBoxSide n p : ℤ) - 1 - z.1, z.2)) := by
  have h1 := isGoodSquare_comp_swap (isGoodSquare_comp_negSnd (isGoodSquare_comp_swap hgood))
  have h2 := isGoodSquare_comp_translate h1 (1 - 2 * x₀ - (goodBoxSide n p : ℤ), 0)
  convert h2 using 1
  · dsimp; omega
  · dsimp; omega
  · ext z; dsimp; congr 1; exact Prod.ext (by omega) (by omega)

private lemma eventuallyOccupied_comp_reflX {c : ℤ} {ξ : (ℤ × ℤ) → SiteState} {z : ℤ × ℤ} :
    EventuallyOccupied (fun w ↦ ξ (c - w.1, w.2)) z ↔ EventuallyOccupied ξ (c - z.1, z.2) := by
  let ξ₁ : (ℤ × ℤ) → SiteState := fun w ↦ ξ (w + (c, 0))
  have heq : (fun w : ℤ × ℤ ↦ ξ (c - w.1, w.2)) = fun w ↦ ξ₁ (-w.1, w.2) := by
    ext w; congr 1; exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  rw [heq, eventuallyOccupied_comp_negFst]
  dsimp [ξ₁]
  rw [eventuallyOccupied_comp_translate]
  have hp : (-z.1, z.2) + (c, (0 : ℤ)) = (c - z.1, z.2) :=
    Prod.ext (by dsimp; omega) (by dsimp; omega)
  rw [hp]

/-! ### Grid propagation helpers -/

private lemma propagate_row_from_seed {ξ : (ℤ × ℤ) → SiteState} {a b y x_seed : ℤ}
    (ha : a ≤ x_seed) (hb : x_seed ≤ b) (hseed : EventuallyOccupied ξ (x_seed, y))
    (hnc : ∀ x, a ≤ x → x ≤ b → ξ (x, y) ≠ .closed)
    (hvert : ∀ x, a ≤ x → x ≤ b →
      EventuallyOccupied ξ (x, y - 1) ∨ EventuallyOccupied ξ (x, y + 1)) :
    ∀ x, a ≤ x → x ≤ b → EventuallyOccupied ξ (x, y) := by
  have hright : ∀ d : ℕ, x_seed + (d : ℤ) ≤ b → EventuallyOccupied ξ (x_seed + (d : ℤ), y) := by
    intro d
    induction d with
    | zero => intro _; simpa using hseed
    | succ d ih =>
      intro hle
      have hx_a : a ≤ x_seed + ↑(d + 1) := by omega
      refine EventuallyOccupied.of_neighbors (hnc _ hx_a hle) ?_ (hvert _ hx_a hle)
      left
      have heq : x_seed + ↑(d + 1) - 1 = x_seed + (d : ℤ) := by omega
      rw [heq]; exact ih (by omega)
  have hleft : ∀ d : ℕ, a ≤ x_seed - (d : ℤ) → EventuallyOccupied ξ (x_seed - (d : ℤ), y) := by
    intro d
    induction d with
    | zero => intro _; simpa using hseed
    | succ d ih =>
      intro hge
      have hx_b : x_seed - ↑(d + 1) ≤ b := by omega
      refine EventuallyOccupied.of_neighbors (hnc _ hge hx_b) ?_ (hvert _ hge hx_b)
      right
      have heq : x_seed - ↑(d + 1) + 1 = x_seed - (d : ℤ) := by omega
      rw [heq]; exact ih (by omega)
  intro x hax hxb
  by_cases hx : x_seed ≤ x
  · have hd : x = x_seed + ((x - x_seed).toNat : ℤ) := by omega
    rw [hd]; exact hright _ (by omega)
  · have hd : x = x_seed - ((x_seed - x).toNat : ℤ) := by omega
    rw [hd]; exact hleft _ (by omega)

private lemma propagate_col_from_seed {ξ : (ℤ × ℤ) → SiteState} {x a b y_seed : ℤ}
    (ha : a ≤ y_seed) (hb : y_seed ≤ b) (hseed : EventuallyOccupied ξ (x, y_seed))
    (hnc : ∀ y, a ≤ y → y ≤ b → ξ (x, y) ≠ .closed)
    (hhoriz : ∀ y, a ≤ y → y ≤ b →
      EventuallyOccupied ξ (x - 1, y) ∨ EventuallyOccupied ξ (x + 1, y)) :
    ∀ y, a ≤ y → y ≤ b → EventuallyOccupied ξ (x, y) := by
  intro y hay hyb
  rw [← Prod.swap_swap (x, y), ← eventuallyOccupied_comp_swap]
  refine propagate_row_from_seed ha hb (eventuallyOccupied_comp_swap.mpr hseed)
    (fun z haz hzb ↦ hnc z haz hzb) (fun z haz hzb ↦ ?_) y hay hyb
  rcases hhoriz z haz hzb with hl | hr
  · left; exact eventuallyOccupied_comp_swap.mpr hl
  · right; exact eventuallyOccupied_comp_swap.mpr hr

private lemma propagate_rect_from_bottom {n p : ℝ} {x₀ y₀ : ℤ} {ξ : (ℤ × ℤ) → SiteState}
    (hgood : IsGoodSquare n p x₀ y₀ ξ) (hL3 : 1 ≤ goodIntervalLen p)
    {x_a y_a : ℤ} {W H : ℕ} (hW : goodIntervalLen p ≤ W)
    (hsub : rectFinset x_a y_a W H ⊆ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p))
    (hnc : ∀ u ∈ rectFinset x_a y_a W H, ξ u ≠ .closed)
    (hbot : ∀ x, x_a ≤ x → x < x_a + (W : ℤ) → EventuallyOccupied ξ (x, y_a - 1)) :
    ∀ u ∈ rectFinset x_a y_a W H, EventuallyOccupied ξ u := by
  have hrow : ∀ h : ℕ, h < H → ∀ x, x_a ≤ x → x < x_a + (W : ℤ) →
      EventuallyOccupied ξ (x, y_a + (h : ℤ)) := by
    intro h
    induction h with
    | zero =>
      intro hh x hx1 hx2
      obtain ⟨u_s, hu_s, ho_s⟩ := (hgood.g3 hL3).1 x_a y_a fun z hz ↦
        hsub (by rw [mem_rectFinset_iff] at hz ⊢; omega)
      rw [mem_rectFinset_iff] at hu_s
      have huy : u_s = (u_s.1, y_a) := Prod.ext rfl (by omega)
      have hres := propagate_row_from_seed (a := x_a) (b := x_a + (W : ℤ) - 1)
        (by omega) (by omega) (EventuallyOccupied.of_occupied (huy ▸ ho_s))
        (fun z hz1 hz2 ↦ hnc (z, y_a) (by rw [mem_rectFinset_iff]; omega))
        (fun z hz1 hz2 ↦ Or.inl (hbot z hz1 (by omega))) x hx1 (by omega)
      simpa using hres
    | succ h ih =>
      intro hh x hx1 hx2
      obtain ⟨u_s, hu_s, ho_s⟩ := (hgood.g3 hL3).1 x_a (y_a + ↑(h + 1)) fun z hz ↦
        hsub (by rw [mem_rectFinset_iff] at hz ⊢; omega)
      rw [mem_rectFinset_iff] at hu_s
      have huy : u_s = (u_s.1, y_a + ↑(h + 1)) := Prod.ext rfl (by omega)
      refine propagate_row_from_seed (a := x_a) (b := x_a + (W : ℤ) - 1)
        (by omega) (by omega) (EventuallyOccupied.of_occupied (huy ▸ ho_s))
        (fun z hz1 hz2 ↦ hnc (z, y_a + ↑(h + 1)) (by rw [mem_rectFinset_iff]; omega))
        (fun z hz1 hz2 ↦ Or.inl ?_) x hx1 (by omega)
      have heq : y_a + ↑(h + 1) - 1 = y_a + (h : ℤ) := by omega
      rw [heq]; exact ih (by omega) z hz1 (by omega)
  intro u hu
  rw [mem_rectFinset_iff] at hu
  have huy : u = (u.1, y_a + ((u.2 - y_a).toNat : ℤ)) := Prod.ext rfl (by omega)
  rw [huy]; exact hrow (u.2 - y_a).toNat (by omega) u.1 hu.1.1 hu.1.2

private lemma propagate_rect_bottom_right {ξ : (ℤ × ℤ) → SiteState} {x_a x_b y_a y_b : ℤ}
    (hnc : ∀ x y, x_a ≤ x → x ≤ x_b → y_a ≤ y → y ≤ y_b → ξ (x, y) ≠ .closed)
    (hbot : ∀ x, x_a ≤ x → x ≤ x_b → EventuallyOccupied ξ (x, y_a - 1))
    (hright : ∀ y, y_a ≤ y → y ≤ y_b → EventuallyOccupied ξ (x_b + 1, y)) :
    ∀ x y, x_a ≤ x → x ≤ x_b → y_a ≤ y → y ≤ y_b → EventuallyOccupied ξ (x, y) := by
  have hstep : ∀ dy : ℕ, y_a + (dy : ℤ) ≤ y_b →
      ∀ dx : ℕ, x_a ≤ x_b - (dx : ℤ) →
      EventuallyOccupied ξ (x_b - (dx : ℤ), y_a + (dy : ℤ)) := by
    intro dy
    induction dy with
    | zero =>
      intro hdy dx
      induction dx with
      | zero =>
        intro hdx
        have hp : (x_b - ((0 : ℕ) : ℤ), y_a + ((0 : ℕ) : ℤ)) = (x_b, y_a) := by simp
        rw [hp]
        exact EventuallyOccupied.of_neighbors
          (hnc x_b y_a (by omega) le_rfl le_rfl (by omega))
          (Or.inr (hright y_a le_rfl (by omega)))
          (Or.inl (hbot x_b (by omega) le_rfl))
      | succ dx ihx =>
        intro hdx
        have hp : (x_b - ↑(dx + 1), y_a + ((0 : ℕ) : ℤ)) = (x_b - ↑(dx + 1), y_a) := by simp
        rw [hp]
        refine EventuallyOccupied.of_neighbors
          (hnc _ y_a hdx (by omega) le_rfl (by omega))
          (Or.inr ?_) (Or.inl (hbot _ hdx (by omega)))
        have heq : x_b - ↑(dx + 1) + 1 = x_b - (dx : ℤ) := by omega
        rw [heq]
        simpa using ihx (by omega)
    | succ dy ihy =>
      intro hdy dx
      induction dx with
      | zero =>
        intro hdx
        have hp : (x_b - ((0 : ℕ) : ℤ), y_a + ↑(dy + 1)) = (x_b, y_a + ↑(dy + 1)) := by simp
        rw [hp]
        refine EventuallyOccupied.of_neighbors
          (hnc x_b _ (by omega) le_rfl (by omega) hdy)
          (Or.inr (hright _ (by omega) hdy))
          (Or.inl ?_)
        have heq : y_a + ↑(dy + 1) - 1 = y_a + (dy : ℤ) := by omega
        rw [heq]
        simpa using ihy (by omega) 0 hdx
      | succ dx ihx =>
        intro hdx
        refine EventuallyOccupied.of_neighbors
          (hnc _ _ hdx (by omega) (by omega) hdy)
          (Or.inr ?_) (Or.inl ?_)
        · have heq : x_b - ↑(dx + 1) + 1 = x_b - (dx : ℤ) := by omega
          rw [heq]; exact ihx (by omega)
        · have heq : y_a + ↑(dy + 1) - 1 = y_a + (dy : ℤ) := by omega
          rw [heq]; exact ihy (by omega) (dx + 1) hdx
  intro x y hx1 hx2 hy1 hy2
  have hx : x = x_b - ((x_b - x).toNat : ℤ) := by omega
  have hy : y = y_a + ((y - y_a).toNat : ℤ) := by omega
  rw [hx, hy]
  exact hstep (y - y_a).toNat (by omega) (x_b - x).toNat (by omega)

/-! ### Elimination descent and infection spread (`main.tex:614-692`) -/

private lemma exists_eliminable_of_S4_closed {n p : ℝ} {x₀ y₀ y_base y₃ x₂ : ℤ}
    {ξ : (ℤ × ℤ) → SiteState} (hgood : IsGoodSquare n p x₀ y₀ ξ)
    (hr : 1 ≤ goodRadius n p) (hy0 : y₀ ≤ y_base) (hy3 : y_base < y₃)
    (hy3H : y₃ + (goodRadius n p : ℤ) ≤ y_base + (goodStripHeight n p : ℤ))
    (hH1N : y_base + (goodStripHeight n p : ℤ) ≤ y₀ + (goodBoxSide n p : ℤ))
    (hx2_lo : x₀ < x₂) (hx2_hi : x₂ < x₀ + (goodBoxSide n p : ℤ))
    (hrow : ∀ x, x₀ ≤ x → x < x₀ + (goodBoxSide n p : ℤ) → EventuallyOccupied ξ (x, y_base - 1))
    (hS2 : ∀ y, y_base ≤ y → y < y_base + (goodStripHeight n p : ℤ) → EventuallyOccupied ξ (x₂, y))
    (hS3 : ∀ u ∈ rectFinset x₀ y₃ (goodBoxSide n p) (goodRadius n p), ξ u ≠ .closed)
    (hS4_ne : ((rectFinset x₀ y_base (x₂ - x₀).toNat (y₃ - y_base).toNat).filter
      fun u ↦ ξ u = .closed).Nonempty) :
    ∃ z ∈ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p),
      ξ z = .closed ∧ ∀ w ∈ gridNeighbors z, EventuallyOccupied ξ w := by
  classical
  let S₄ := rectFinset x₀ y_base (x₂ - x₀).toNat (y₃ - y_base).toNat
  have hmemS₄ : ∀ z : ℤ × ℤ, z ∈ S₄ ↔ (x₀ ≤ z.1 ∧ z.1 < x₂) ∧ (y_base ≤ z.2 ∧ z.2 < y₃) := by
    intro z; rw [mem_rectFinset_iff]; omega
  have hS₄_sub : S₄ ⊆ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p) := by
    intro z hz; rw [hmemS₄] at hz; rw [mem_rectFinset_iff]; omega
  let GoodCand : (ℤ × ℤ) → Prop := fun z ↦
    ξ z = .closed ∧ ∀ w : ℤ × ℤ, z.1 < w.1 → w.1 < x₂ → y_base ≤ w.2 →
      w.2 ≤ z.2 + (goodRadius n p : ℤ) → ξ w ≠ .closed
  have hcand_ne : (S₄.filter GoodCand).Nonempty := by
    obtain ⟨z₁, hz₁, hmax₁⟩ := Finset.exists_max_image _ Prod.fst hS4_ne
    rw [Finset.mem_filter] at hz₁
    refine ⟨z₁, Finset.mem_filter.mpr ⟨hz₁.1, hz₁.2, ?_⟩⟩
    intro w hw1 hw2 hw3 hw4 hcw
    rw [hmemS₄] at hz₁
    by_cases hwy : w.2 < y₃
    · have hwS₄ : w ∈ S₄.filter (fun u ↦ ξ u = .closed) :=
        Finset.mem_filter.mpr ⟨(hmemS₄ w).mpr ⟨⟨by omega, hw2⟩, ⟨hw3, hwy⟩⟩, hcw⟩
      have := hmax₁ w hwS₄
      omega
    · have hwS₃ : w ∈ rectFinset x₀ y₃ (goodBoxSide n p) (goodRadius n p) := by
        rw [mem_rectFinset_iff]; omega
      exact hS3 w hwS₃ hcw
  obtain ⟨z_l, hz_l, hmin_l⟩ := Finset.exists_min_image (S₄.filter GoodCand) Prod.snd hcand_ne
  rw [Finset.mem_filter] at hz_l
  rcases hz_l with ⟨hz_lS₄, hcz_l, hclear_l⟩
  have hz_lS : z_l ∈ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p) := hS₄_sub hz_lS₄
  have hz_l_bounds := (hmemS₄ z_l).mp hz_lS₄
  have hg5_l := hgood.g5 z_l hz_lS hcz_l
  -- Show R = [z_l.1 - r, x₂ - 1] × [y_base, z_l.2 - 1] contains no closed sites
  let R := rectFinset (z_l.1 - (goodRadius n p : ℤ)) y_base
    (x₂ - (z_l.1 - (goodRadius n p : ℤ))).toNat (z_l.2 - y_base).toNat
  have hmemR : ∀ w : ℤ × ℤ, w ∈ R ↔
      (z_l.1 - (goodRadius n p : ℤ) ≤ w.1 ∧ w.1 < x₂) ∧ (y_base ≤ w.2 ∧ w.2 < z_l.2) := by
    intro w; rw [mem_rectFinset_iff]; omega
  have hR_clear : ∀ w ∈ R, ξ w ≠ .closed := by
    by_contra hR_not
    push Not at hR_not
    have hR_ne : (R.filter fun w ↦ ξ w = .closed).Nonempty := by
      rcases hR_not with ⟨w, hwR, hcw⟩
      exact ⟨w, Finset.mem_filter.mpr ⟨hwR, hcw⟩⟩
    obtain ⟨z', hz', hmax'⟩ := Finset.exists_max_image _ Prod.fst hR_ne
    rw [Finset.mem_filter, hmemR] at hz'
    rcases hz' with ⟨⟨⟨hz'1_lo, hz'1_hi⟩, ⟨hz'2_lo, hz'2_hi⟩⟩, hcz'⟩
    have hz'S₄ : z' ∈ S₄ := (hmemS₄ z').mpr ⟨⟨by omega, hz'1_hi⟩, ⟨hz'2_lo, by omega⟩⟩
    have hz'S : z' ∈ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p) := hS₄_sub hz'S₄
    have huz' : z'.1 < z_l.1 := by
      have hle : z'.1 ≤ z_l.1 := by
        by_contra hgt
        exact hclear_l z' (by omega) hz'1_hi hz'2_lo (by omega) hcz'
      rcases hle.eq_or_lt with heq | hlt
      · have h := hgood.g6 z' hz'S z_l hz_lS hcz' hcz_l (Or.inl heq)
        have := (Prod.mk.inj h).2
        omega
      · exact hlt
    have hdist := hgood.g1 z_l hz_lS z' hz'S
      (fun heq ↦ by have := (Prod.mk.inj heq).2; omega) hcz_l hcz'
    rw [lInfDistZ2_def] at hdist
    have hv_gap : z'.2 + (goodRadius n p : ℤ) < z_l.2 := by omega
    have hcand' : GoodCand z' := by
      refine ⟨hcz', fun w hw1 hw2 hw3 hw4 hcw ↦ ?_⟩
      have hwR : w ∈ R.filter (fun u ↦ ξ u = .closed) :=
        Finset.mem_filter.mpr ⟨(hmemR w).mpr ⟨⟨by omega, hw2⟩, ⟨hw3, by omega⟩⟩, hcw⟩
      have := hmax' w hwR
      omega
    have hmin_le := hmin_l z' (Finset.mem_filter.mpr ⟨hz'S₄, hcand'⟩)
    omega
  -- Propagate infection through R and [z_l.1 + 1, x₂ - 1] × [z_l.2, z_l.2 + r]
  have hx2_sub_add : x₂ - 1 + 1 = x₂ := by omega
  have hR_occ : ∀ x y, z_l.1 - (goodRadius n p : ℤ) ≤ x → x ≤ x₂ - 1 →
      y_base ≤ y → y ≤ z_l.2 - 1 → EventuallyOccupied ξ (x, y) :=
    propagate_rect_bottom_right
      (fun x y hx1 hx2 hy1 hy2 ↦
        hR_clear (x, y) ((hmemR (x, y)).mpr ⟨⟨hx1, by omega⟩, ⟨hy1, by omega⟩⟩))
      (fun x hx1 hx2 ↦ hrow x (by omega) (by omega))
      (fun y hy1 hy2 ↦ by rw [hx2_sub_add]; exact hS2 y hy1 (by omega))
  have hSouth_seg : ∀ x, z_l.1 - (goodRadius n p : ℤ) ≤ x → x ≤ x₂ - 1 →
      EventuallyOccupied ξ (x, z_l.2 - 1) := by
    intro x hx1 hx2
    by_cases hvy : z_l.2 = y_base
    · rw [hvy]; exact hrow x (by omega) (by omega)
    · exact hR_occ x (z_l.2 - 1) hx1 hx2 (by omega) le_rfl
  have hUR_occ : ∀ x y, z_l.1 + 1 ≤ x → x ≤ x₂ - 1 →
      z_l.2 ≤ y → y ≤ z_l.2 + (goodRadius n p : ℤ) → EventuallyOccupied ξ (x, y) :=
    propagate_rect_bottom_right
      (fun x y hx1 hx2 hy1 hy2 ↦ hclear_l (x, y) (by omega) (by omega) (by omega) hy2)
      (fun x hx1 hx2 ↦ hSouth_seg x (by omega) hx2)
      (fun y hy1 hy2 ↦ by rw [hx2_sub_add]; exact hS2 y (by omega) (by omega))
  have hEast_seg : ∀ y, z_l.2 ≤ y → y ≤ z_l.2 + (goodRadius n p : ℤ) →
      EventuallyOccupied ξ (z_l.1 + 1, y) := by
    intro y hy1 hy2
    by_cases hux : z_l.1 + 1 = x₂
    · rw [hux]; exact hS2 y (by omega) (by omega)
    · exact hUR_occ (z_l.1 + 1) y le_rfl (by omega) hy1 hy2
  -- Conclude all 4 neighbors of z_l are EventuallyOccupied
  obtain ⟨_, ⟨dW, hdW, _, hoW⟩, ⟨dN, hdN, _, hoN⟩, _⟩ := hgood.g2 z_l hz_lS hcz_l
  rw [Finset.mem_Icc] at hdW hdN
  have hWest_nb : EventuallyOccupied ξ (z_l.1 - 1, z_l.2) := by
    refine propagate_row_from_seed (a := z_l.1 - (goodRadius n p : ℤ)) (b := z_l.1 - 1)
      (x_seed := z_l.1 - (dW : ℤ)) (by omega) (by omega) (EventuallyOccupied.of_occupied hoW)
      (fun x hx1 hx2 hc ↦ ?_) (fun x hx1 hx2 ↦ Or.inl (hSouth_seg x hx1 (by omega)))
      (z_l.1 - 1) (by omega) le_rfl
    have hxS : (x, z_l.2) ∈ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p) := by
      rw [mem_rectFinset_iff]; omega
    have hd := hgood.g1 z_l hz_lS (x, z_l.2) hxS
      (fun h ↦ by have := (Prod.mk.inj h).1; omega) hcz_l hc
    rw [lInfDistZ2_def] at hd; omega
  have hNorth_nb : EventuallyOccupied ξ (z_l.1, z_l.2 + 1) := by
    refine propagate_col_from_seed (a := z_l.2 + 1) (b := z_l.2 + (goodRadius n p : ℤ))
      (y_seed := z_l.2 + (dN : ℤ)) (by omega) (by omega) (EventuallyOccupied.of_occupied hoN)
      (fun y hy1 hy2 hc ↦ ?_) (fun y hy1 hy2 ↦ Or.inr (hEast_seg y (by omega) hy2))
      (z_l.2 + 1) le_rfl (by omega)
    have hyS : (z_l.1, y) ∈ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p) := by
      rw [mem_rectFinset_iff]; omega
    have hd := hgood.g1 z_l hz_lS (z_l.1, y) hyS
      (fun h ↦ by have := (Prod.mk.inj h).2; omega) hcz_l hc
    rw [lInfDistZ2_def] at hd; omega
  refine ⟨z_l, hz_lS, hcz_l, fun w hw ↦ ?_⟩
  rw [mem_gridNeighbors_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact hEast_seg z_l.2 le_rfl (by omega)
  · exact hWest_nb
  · exact hNorth_nb
  · exact hSouth_seg z_l.1 (by omega) (by omega)

private lemma exists_eliminable_closed_site {n p : ℝ} (hn : 12 ≤ n) (hnp : n ≤ Real.log p⁻¹)
    (hp0 : 0 < p) (hphalf : p ≤ 1 / 2) {x₀ y₀ : ℤ} {ξ : (ℤ × ℤ) → SiteState}
    (hgood : IsGoodSquare n p x₀ y₀ ξ)
    (hbot : ∀ u ∈ outsideBoundaryInterval x₀ y₀ (goodBoxSide n p) .bottom, EventuallyOccupied ξ u)
    (hcl_ne : ((rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p)).filter
      fun u ↦ ξ u = .closed).Nonempty) :
    ∃ z ∈ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p),
      ξ z = .closed ∧ ∀ w ∈ gridNeighbors z, EventuallyOccupied ξ w := by
  obtain ⟨hr, hL3, hH1_pig, hN_pig, hH1N⟩ := goodSquare_param_bounds hn hnp hp0 hphalf
  have hk3 : 3 ≤ ⌊n / 4⌋₊ := Nat.le_floor (by push_cast; linarith)
  have h4r_H1 : 4 * goodRadius n p ≤ goodStripHeight n p :=
    (Nat.mul_le_mul_right _ (by omega : 4 ≤ ⌊n / 4⌋₊ + 1)).trans hH1_pig
  have h4L_N : 4 * goodIntervalLen p ≤ goodBoxSide n p :=
    (Nat.mul_le_mul_right _ (by omega : 4 ≤ ⌊n / 4⌋₊ + 1)).trans hN_pig
  have h1H1 : 1 ≤ goodStripHeight n p := by omega
  have h1N : 1 ≤ goodBoxSide n p := by omega
  -- Pick closed site zStar minimizing y-coordinate in S
  obtain ⟨zStar, hzStar, hmin_y⟩ := Finset.exists_min_image _ Prod.snd hcl_ne
  rw [Finset.mem_filter] at hzStar
  rcases hzStar with ⟨hzStarS, hczStar⟩
  have hzStar_bds := mem_rectFinset_iff.mp hzStarS
  have hg5_star := hgood.g5 zStar hzStarS hczStar
  -- All rows [y₀ - 1, zStar.2 - 1] across width [x₀, x₀ + N - 1] are eventually occupied
  have hbot_row : ∀ x, x₀ ≤ x → x < x₀ + (goodBoxSide n p : ℤ) →
      EventuallyOccupied ξ (x, y₀ - 1) :=
    fun x hx1 hx2 ↦ hbot (x, y₀ - 1) (by
      rw [outsideBoundaryInterval_bottom, mem_rectFinset_iff]; omega)
  have hbelow_occ : ∀ x y, x₀ ≤ x → x < x₀ + (goodBoxSide n p : ℤ) →
      y₀ - 1 ≤ y → y < zStar.2 → EventuallyOccupied ξ (x, y) := by
    have hrect := propagate_rect_from_bottom hgood hL3 (W := goodBoxSide n p)
      (H := (zStar.2 - y₀).toNat) (by omega)
      (fun u hu ↦ by rw [mem_rectFinset_iff] at hu ⊢; omega)
      (fun u hu hc ↦ by
        rw [mem_rectFinset_iff] at hu
        have huS : u ∈ (rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p)).filter
            (fun v ↦ ξ v = .closed) :=
          Finset.mem_filter.mpr ⟨by rw [mem_rectFinset_iff]; omega, hc⟩
        have := hmin_y u huS
        omega)
      hbot_row
    intro x y hx1 hx2 hy1 hy2
    by_cases hy : y = y₀ - 1
    · rw [hy]; exact hbot_row x hx1 hx2
    · exact hrect (x, y) (by rw [mem_rectFinset_iff]; omega)
  -- Choose y_base and closed-free horizontal strip S₃ = rectFinset x₀ y₃ N r ⊆ S₁
  obtain ⟨y_base, y₃, hy0, hy3, hy3H, hH1N', hbase_le, hz_lt_y3, hS3_clear⟩ :
      ∃ y_base y₃ : ℤ, y₀ ≤ y_base ∧ y_base < y₃ ∧
        y₃ + (goodRadius n p : ℤ) ≤ y_base + (goodStripHeight n p : ℤ) ∧
        y_base + (goodStripHeight n p : ℤ) ≤ y₀ + (goodBoxSide n p : ℤ) ∧
        y_base ≤ zStar.2 ∧ zStar.2 < y₃ ∧
        ∀ u ∈ rectFinset x₀ y₃ (goodBoxSide n p) (goodRadius n p), ξ u ≠ .closed := by
    by_cases hcase : zStar.2 ≤ y₀ + (goodBoxSide n p : ℤ) - (goodStripHeight n p : ℤ)
    · let y_base := zStar.2
      have hS1_sub : rectFinset x₀ y_base (goodBoxSide n p) (goodStripHeight n p) ⊆
          rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p) :=
        fun u hu ↦ by rw [mem_rectFinset_iff] at hu ⊢; dsimp [y_base] at hu; omega
      have hcard : ((rectFinset x₀ y_base (goodBoxSide n p) (goodStripHeight n p)).filter
          fun u ↦ ξ u = .closed).card ≤ ⌊n / 4⌋₊ :=
        Nat.le_floor ((hgood.g4 h1N h1H1).1 x₀ y_base hS1_sub)
      let B : ℕ → Finset (ℤ × ℤ) := fun i ↦
        rectFinset x₀ (y_base + (i : ℤ) * (goodRadius n p : ℤ)) (goodBoxSide n p) (goodRadius n p)
      have hdisj : (Finset.range (⌊n / 4⌋₊ + 1) : Set ℕ).PairwiseDisjoint B := by
        intro i _ j _ hij
        change Disjoint (B i) (B j)
        rw [Finset.disjoint_left]
        intro u hui huj
        rw [mem_rectFinset_iff] at hui huj
        rcases hij.lt_or_gt with hlt | hgt
        · have : (i + 1 : ℤ) * (goodRadius n p : ℤ) ≤ (j : ℤ) * (goodRadius n p : ℤ) :=
            mul_le_mul_of_nonneg_right (by omega) (by omega)
          nlinarith
        · have : (j + 1 : ℤ) * (goodRadius n p : ℤ) ≤ (i : ℤ) * (goodRadius n p : ℤ) :=
            mul_le_mul_of_nonneg_right (by omega) (by omega)
          nlinarith
      obtain ⟨i, hi, hi_disj⟩ := exists_disjoint_block_of_card_le hcard B hdisj
      rw [Finset.mem_range] at hi
      have hi_pos : 1 ≤ i := by
        by_contra hi0
        have hi0' : i = 0 := by omega
        subst hi0'
        have hzB0 : zStar ∈ B 0 := by dsimp [B, y_base]; rw [mem_rectFinset_iff]; omega
        have hzS1 : zStar ∈ rectFinset x₀ y_base (goodBoxSide n p) (goodStripHeight n p) := by
          dsimp [y_base]; rw [mem_rectFinset_iff]; omega
        exact hi_disj zStar hzB0 (Finset.mem_filter.mpr ⟨hzS1, hczStar⟩)
      have hir_le : (i + 1) * goodRadius n p ≤ goodStripHeight n p :=
        (Nat.mul_le_mul_right _ hi).trans hH1_pig
      have hir_pos : (goodRadius n p : ℤ) ≤ (i : ℤ) * (goodRadius n p : ℤ) := by
        have h1i : (1 : ℤ) ≤ (i : ℤ) := by omega
        simpa using mul_le_mul_of_nonneg_right h1i (by positivity : (0 : ℤ) ≤ goodRadius n p)
      have hir_up : (i : ℤ) * (goodRadius n p : ℤ) + (goodRadius n p : ℤ) ≤
          (goodStripHeight n p : ℤ) := by
        have : (((i + 1) * goodRadius n p : ℕ) : ℤ) ≤ (goodStripHeight n p : ℤ) :=
          Nat.cast_le.mpr hir_le
        push_cast at this; linarith
      refine ⟨y_base, y_base + (i : ℤ) * (goodRadius n p : ℤ), by dsimp [y_base]; omega,
        by omega, by omega, by dsimp [y_base]; omega, le_rfl, by dsimp [y_base]; omega,
        fun u hu hc ↦ ?_⟩
      have huS1 : u ∈ rectFinset x₀ y_base (goodBoxSide n p) (goodStripHeight n p) := by
        rw [mem_rectFinset_iff] at hu ⊢; omega
      exact hi_disj u hu (Finset.mem_filter.mpr ⟨huS1, hc⟩)
    · let y_base := y₀ + (goodBoxSide n p : ℤ) - (goodStripHeight n p : ℤ)
      let y₃ := y₀ + (goodBoxSide n p : ℤ) - (goodRadius n p : ℤ)
      refine ⟨y_base, y₃, by dsimp [y_base]; omega, by dsimp [y_base, y₃]; omega,
        by dsimp [y_base, y₃]; omega, by dsimp [y_base]; omega,
        by dsimp [y_base]; omega, by dsimp [y₃]; omega, ?_⟩
      intro u hu hc
      have huS : u ∈ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p) := by
        rw [mem_rectFinset_iff] at hu ⊢; dsimp [y₃] at hu; omega
      have hg5u := hgood.g5 u huS hc
      rw [mem_rectFinset_iff] at hu; dsimp [y₃] at hu; omega
  -- Choose closed-free vertical strip S₂ = rectFinset x₂ y_base L₃ H₁ ⊆ S₁
  have hS1_sub : rectFinset x₀ y_base (goodBoxSide n p) (goodStripHeight n p) ⊆
      rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p) :=
    fun u hu ↦ by rw [mem_rectFinset_iff] at hu ⊢; omega
  have hcard_S1 : ((rectFinset x₀ y_base (goodBoxSide n p) (goodStripHeight n p)).filter
      fun u ↦ ξ u = .closed).card ≤ ⌊n / 4⌋₊ :=
    Nat.le_floor ((hgood.g4 h1N h1H1).1 x₀ y_base hS1_sub)
  let C : ℕ → Finset (ℤ × ℤ) := fun j ↦
    rectFinset (x₀ + (j : ℤ) * (goodIntervalLen p : ℤ)) y_base
      (goodIntervalLen p) (goodStripHeight n p)
  have hC_disj : (Finset.range (⌊n / 4⌋₊ + 1) : Set ℕ).PairwiseDisjoint C := by
    intro i _ j _ hij
    change Disjoint (C i) (C j)
    rw [Finset.disjoint_left]
    intro u hui huj
    rw [mem_rectFinset_iff] at hui huj
    rcases hij.lt_or_gt with hlt | hgt
    · have : (i + 1 : ℤ) * (goodIntervalLen p : ℤ) ≤ (j : ℤ) * (goodIntervalLen p : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      nlinarith
    · have : (j + 1 : ℤ) * (goodIntervalLen p : ℤ) ≤ (i : ℤ) * (goodIntervalLen p : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      nlinarith
  obtain ⟨j, hj, hj_disj⟩ := exists_disjoint_block_of_card_le hcard_S1 C hC_disj
  rw [Finset.mem_range] at hj
  have hjL_le : (j + 1) * goodIntervalLen p ≤ goodBoxSide n p :=
    (Nat.mul_le_mul_right _ hj).trans hN_pig
  let x₂ := x₀ + (j : ℤ) * (goodIntervalLen p : ℤ)
  have hx2_bounds : x₀ ≤ x₂ ∧ x₂ + (goodIntervalLen p : ℤ) ≤ x₀ + (goodBoxSide n p : ℤ) := by
    have hj_nn : (0 : ℤ) ≤ (j : ℤ) * (goodIntervalLen p : ℤ) := by positivity
    have hj_up : (((j + 1) * goodIntervalLen p : ℕ) : ℤ) ≤ (goodBoxSide n p : ℤ) :=
      Nat.cast_le.mpr hjL_le
    push_cast at hj_up
    exact ⟨by dsimp [x₂]; omega, by dsimp [x₂]; linarith⟩
  have hS2_sub : rectFinset x₂ y_base (goodIntervalLen p) (goodStripHeight n p) ⊆
      rectFinset x₀ y_base (goodBoxSide n p) (goodStripHeight n p) :=
    fun u hu ↦ by rw [mem_rectFinset_iff] at hu ⊢; omega
  have hS2_clear : ∀ u ∈ rectFinset x₂ y_base (goodIntervalLen p) (goodStripHeight n p),
      ξ u ≠ .closed :=
    fun u hu hc ↦ hj_disj u hu (Finset.mem_filter.mpr ⟨hS2_sub hu, hc⟩)
  have hrow_base : ∀ x, x₀ ≤ x → x < x₀ + (goodBoxSide n p : ℤ) →
      EventuallyOccupied ξ (x, y_base - 1) :=
    fun x hx1 hx2 ↦ hbelow_occ x (y_base - 1) hx1 hx2 (by omega) (by omega)
  have hS2_occ : ∀ u ∈ rectFinset x₂ y_base (goodIntervalLen p) (goodStripHeight n p),
      EventuallyOccupied ξ u :=
    propagate_rect_from_bottom hgood hL3 le_rfl (hS2_sub.trans hS1_sub) hS2_clear
      (fun x hx1 hx2 ↦ hrow_base x (by omega) (by omega))
  -- Split according to whether zStar lies left of S₂ (S₄) or right of S₂ (S₅)
  have hz_not_S2 : zStar ∉ rectFinset x₂ y_base (goodIntervalLen p) (goodStripHeight n p) :=
    fun hm ↦ hS2_clear zStar hm hczStar
  have hz_side : zStar.1 < x₂ ∨ x₂ + (goodIntervalLen p : ℤ) ≤ zStar.1 := by
    by_contra hmid
    exact hz_not_S2 (by rw [mem_rectFinset_iff]; omega)
  rcases hz_side with hleft | hright
  · refine exists_eliminable_of_S4_closed hgood hr hy0 hy3 hy3H hH1N'
      (by omega) (by omega) hrow_base
      (fun y hy1 hy2 ↦ hS2_occ (x₂, y) (by rw [mem_rectFinset_iff]; omega)) hS3_clear ?_
    exact ⟨zStar, Finset.mem_filter.mpr ⟨by rw [mem_rectFinset_iff]; omega, hczStar⟩⟩
  · -- Reflect horizontally via x ↦ 2 * x₀ + N - 1 - x to map zStar into S₄'
    let f : ℤ × ℤ → ℤ × ℤ := fun z ↦ (2 * x₀ + (goodBoxSide n p : ℤ) - 1 - z.1, z.2)
    let ξR : (ℤ × ℤ) → SiteState := fun z ↦ ξ (f z)
    let x₂' := 2 * x₀ + (goodBoxSide n p : ℤ) - x₂ - (goodIntervalLen p : ℤ)
    obtain ⟨w, hwS, hcw, hw_nb⟩ := exists_eliminable_of_S4_closed (ξ := ξR)
      (x₂ := x₂') (isGoodSquare_comp_reflX hgood) hr hy0 hy3 hy3H hH1N'
      (by dsimp [x₂']; omega) (by dsimp [x₂']; omega)
      (fun x hx1 hx2 ↦ eventuallyOccupied_comp_reflX.mpr
        (hrow_base (2 * x₀ + (goodBoxSide n p : ℤ) - 1 - x) (by omega) (by omega)))
      (fun y hy1 hy2 ↦ by
        rw [eventuallyOccupied_comp_reflX]
        have hx_eq : 2 * x₀ + (goodBoxSide n p : ℤ) - 1 - (x₂', y).1 =
            x₂ + (goodIntervalLen p : ℤ) - 1 := by dsimp [x₂']; omega
        rw [hx_eq]
        exact hS2_occ (x₂ + (goodIntervalLen p : ℤ) - 1, y) (by rw [mem_rectFinset_iff]; omega))
      (fun u hu ↦ hS3_clear (f u) (by rw [mem_rectFinset_iff] at hu ⊢; dsimp [f]; omega))
      ⟨f zStar, Finset.mem_filter.mpr ⟨by rw [mem_rectFinset_iff]; dsimp [f, x₂']; omega,
        by dsimp [ξR, f]; convert hczStar using 2; exact Prod.ext (by omega) rfl⟩⟩
    refine ⟨f w, by rw [mem_rectFinset_iff] at hwS ⊢; dsimp [f]; omega, hcw, fun v hv ↦ ?_⟩
    have hfv : f v ∈ gridNeighbors w := by
      rw [mem_gridNeighbors_iff] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl
      · right; left; exact Prod.ext (by dsimp [f]; omega) rfl
      · left; exact Prod.ext (by dsimp [f]; omega) rfl
      · right; right; left; exact Prod.ext (by dsimp [f]; omega) rfl
      · right; right; right; exact Prod.ext (by dsimp [f]; omega) rfl
    have hoccR := hw_nb (f v) hfv
    rw [eventuallyOccupied_comp_reflX] at hoccR
    convert hoccR using 1
    exact Prod.ext (by dsimp [f]; omega) rfl

private lemma eventuallyOccupied_of_isGoodSquare_bottom {n p : ℝ} (hn : 12 ≤ n)
    (hnp : n ≤ Real.log p⁻¹) (hp0 : 0 < p) (hphalf : p ≤ 1 / 2) :
    ∀ c : ℕ, ∀ {x₀ y₀ : ℤ} {ξ : (ℤ × ℤ) → SiteState},
      ((rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p)).filter
        fun u ↦ ξ u = .closed).card = c →
      IsGoodSquare n p x₀ y₀ ξ →
      (∀ u ∈ outsideBoundaryInterval x₀ y₀ (goodBoxSide n p) .bottom, EventuallyOccupied ξ u) →
      ∀ u ∈ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p),
        ξ u ≠ .closed → EventuallyOccupied ξ u := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro x₀ y₀ ξ hcard hgood hbot
    classical
    let S := rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p)
    obtain ⟨_, hL3, _, hN_pig, _⟩ := goodSquare_param_bounds hn hnp hp0 hphalf
    by_cases hcl_empty : (S.filter fun u ↦ ξ u = .closed) = ∅
    · have hnc : ∀ u ∈ S, ξ u ≠ .closed := fun u hu hc ↦ by
        have : u ∈ S.filter (fun v ↦ ξ v = .closed) := Finset.mem_filter.mpr ⟨hu, hc⟩
        rw [hcl_empty] at this; exact Finset.notMem_empty u this
      intro u hu _
      exact propagate_rect_from_bottom hgood hL3 (le_trans (Nat.le_mul_of_pos_left _ (by omega))
        hN_pig) Finset.Subset.rfl hnc
        (fun x hx1 hx2 ↦ hbot (x, y₀ - 1) (by
          rw [outsideBoundaryInterval_bottom, mem_rectFinset_iff]; omega)) u hu
    · have hcl_ne : (S.filter fun u ↦ ξ u = .closed).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hcl_empty
      obtain ⟨z, hzS, hcz, hz_nb⟩ :=
        exists_eliminable_closed_site hn hnp hp0 hphalf hgood hbot hcl_ne
      let ξ' := Function.update ξ z .occupied
      have hle : ξ ≤ ξ' := fun w ↦ by
        by_cases hw : w = z
        · subst hw; simp [ξ']
        · simp [ξ', Function.update_of_ne hw]
      have hcard_lt : (S.filter fun u ↦ ξ' u = .closed).card < c := by
        rw [← hcard]
        refine Finset.card_lt_card ⟨fun u hu ↦ ?_, fun hsub ↦ ?_⟩
        · rw [Finset.mem_filter] at hu ⊢
          by_cases huz : u = z
          · subst huz; simp [ξ'] at hu
          · exact ⟨hu.1, by simpa [ξ', Function.update_of_ne huz] using hu.2⟩
        · have hz_mem : z ∈ S.filter (fun u ↦ ξ' u = .closed) :=
            hsub (Finset.mem_filter.mpr ⟨hzS, hcz⟩)
          rw [Finset.mem_filter] at hz_mem
          simp [ξ'] at hz_mem
      have hgood' : IsGoodSquare n p x₀ y₀ ξ' := isGoodSquare_update_occupied hgood z
      have hbot' : ∀ u ∈ outsideBoundaryInterval x₀ y₀ (goodBoxSide n p) .bottom,
          EventuallyOccupied ξ' u :=
        fun u hu ↦ (hbot u hu).mono hle
      have hkey := mbpFinal_eq_off_of_neighbors_eventuallyOccupied (x := z) (ξ₁ := ξ) (ξ₂ := ξ')
        (fun y hy ↦ (Function.update_of_ne hy .occupied ξ).symm)
        hz_nb (fun w hw ↦ (hz_nb w hw).mono hle)
      intro u hu hnc_u
      have huz : u ≠ z := fun heq ↦ hnc_u (heq ▸ hcz)
      have hnc_u' : ξ' u ≠ .closed := by simpa [ξ', Function.update_of_ne huz] using hnc_u
      have hocc' := ih _ hcard_lt rfl hgood' hbot' u hu hnc_u'
      rw [← mbpFinal_eq_occupied_iff, hkey u huz, mbpFinal_eq_occupied_iff]
      exact hocc'

/-- Under conditions `(G1)`–`(G6)` (`IsGoodSquare n p x₀ y₀ ξ`) and asymptotic parameter bounds
$12 \le n \le \log(1/p)$ and $0 < p \le 1/2$, if one outside boundary interval of the $N \times N$
square $S$ becomes completely occupied, then every non-closed site of $S$ also becomes eventually
occupied (`main.tex:614-617`). -/
theorem eventuallyOccupied_of_isGoodSquare {n p : ℝ} (hn : 12 ≤ n) (hnp : n ≤ Real.log p⁻¹)
    (hp0 : 0 < p) (hphalf : p ≤ 1 / 2) {x₀ y₀ : ℤ} {ξ : (ℤ × ℤ) → SiteState}
    (hgood : IsGoodSquare n p x₀ y₀ ξ) {side : LatticeSide}
    (hside : ∀ u ∈ outsideBoundaryInterval x₀ y₀ (goodBoxSide n p) side, EventuallyOccupied ξ u) :
    ∀ u ∈ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p),
      ξ u ≠ .closed → EventuallyOccupied ξ u := by
  cases side with
  | bottom =>
    exact eventuallyOccupied_of_isGoodSquare_bottom hn hnp hp0 hphalf _ rfl hgood hside
  | top =>
    intro u hu hnc
    have hbot' : ∀ v ∈ outsideBoundaryInterval x₀ (1 - y₀ - (goodBoxSide n p : ℤ))
        (goodBoxSide n p) .bottom, EventuallyOccupied (fun z ↦ ξ (z.1, -z.2)) v := by
      intro v hv
      rw [eventuallyOccupied_comp_negSnd]
      refine hside (v.1, -v.2) ?_
      rw [outsideBoundaryInterval_bottom, mem_rectFinset_iff] at hv
      rw [outsideBoundaryInterval_top, mem_rectFinset_iff]; omega
    have hocc := eventuallyOccupied_of_isGoodSquare_bottom hn hnp hp0 hphalf _ rfl
      (isGoodSquare_comp_negSnd hgood) hbot' (u.1, -u.2)
      (by rw [mem_rectFinset_iff] at hu ⊢; omega) (by simpa using hnc)
    simpa using eventuallyOccupied_comp_negSnd.mp hocc
  | left =>
    intro u hu hnc
    have hbot' : ∀ v ∈ outsideBoundaryInterval y₀ x₀ (goodBoxSide n p) .bottom,
        EventuallyOccupied (ξ ∘ Prod.swap) v := by
      intro v hv
      rw [eventuallyOccupied_comp_swap]
      refine hside v.swap ?_
      rw [outsideBoundaryInterval_bottom, mem_rectFinset_iff] at hv
      rw [outsideBoundaryInterval_left, mem_rectFinset_iff]; exact ⟨hv.2, hv.1⟩
    have hocc := eventuallyOccupied_of_isGoodSquare_bottom hn hnp hp0 hphalf _ rfl
      (isGoodSquare_comp_swap hgood) hbot' u.swap
      (by rw [mem_rectFinset_iff] at hu ⊢; exact ⟨hu.2, hu.1⟩) hnc
    simpa using eventuallyOccupied_comp_swap.mp hocc
  | right =>
    intro u hu hnc
    let ξS := ξ ∘ Prod.swap
    have hbot' : ∀ v ∈ outsideBoundaryInterval y₀ (1 - x₀ - (goodBoxSide n p : ℤ))
        (goodBoxSide n p) .bottom, EventuallyOccupied (fun z ↦ ξS (z.1, -z.2)) v := by
      intro v hv
      rw [eventuallyOccupied_comp_negSnd, eventuallyOccupied_comp_swap]
      refine hside (-v.2, v.1) ?_
      rw [outsideBoundaryInterval_bottom, mem_rectFinset_iff] at hv
      rw [outsideBoundaryInterval_right, mem_rectFinset_iff]; omega
    have hocc := eventuallyOccupied_of_isGoodSquare_bottom hn hnp hp0 hphalf _ rfl
      (isGoodSquare_comp_negSnd (isGoodSquare_comp_swap hgood)) hbot' (u.2, -u.1)
      (by rw [mem_rectFinset_iff] at hu ⊢; omega) (by simpa [ξS] using hnc)
    rw [eventuallyOccupied_comp_negSnd, eventuallyOccupied_comp_swap] at hocc
    simpa using hocc

/-- Specialization of `eventuallyOccupied_of_isGoodSquare` to the lattice partition box
`goodBox n p z` (`main.tex:540`, `614-617`). -/
theorem eventuallyOccupied_of_isGoodBox {n p : ℝ} (hn : 12 ≤ n) (hnp : n ≤ Real.log p⁻¹)
    (hp0 : 0 < p) (hphalf : p ≤ 1 / 2) {z : ℤ × ℤ} {ξ : (ℤ × ℤ) → SiteState}
    (hgood : IsGoodBox n p z ξ) {side : LatticeSide}
    (hside : ∀ u ∈ boxOutsideBoundaryInterval n p z side, EventuallyOccupied ξ u) :
    ∀ u ∈ goodBox n p z, ξ u ≠ .closed → EventuallyOccupied ξ u := by
  rw [isGoodBox_iff] at hgood
  rw [boxOutsideBoundaryInterval_def] at hside
  rw [goodBox_def]
  exact eventuallyOccupied_of_isGoodSquare hn hnp hp0 hphalf hgood hside

end Papers.arxiv_2503_15746
