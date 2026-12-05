module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, "A Calogero Model with root
   string representatives of infinite order Coxeter orbits", arXiv:2509.01738,
   https://arxiv.org/abs/2509.01738, DOI: https://doi.org/10.1088/1742-6596/3152/1/012001.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01738.RootSpacePotential

/-!
# Hyperbolic Level-$0$ Slices, Affine Level-$r$ Decomposition, and Lowest-Level Coincidence

Positive Diophantine root-sum slices (`posDiophantineRoots`, `posDiophantineRootsAtLevel`) and
non-invariance of the $q_0 = 0$ slice under the hyperbolic generator $\sigma_{-1}$ (`weylRefl 0`),
together with the affine level-$r$ partition (`affLevelRoots`, `affLevelPotential`), finiteness of
each level ($6$ roots at $r = 0$, $12$ roots at $r + 1$), non-invariance of level $0$ under
$\sigma_0$ (`weylRefl 1`), level-sum convergence (`HasSum`) to `affinePosRootPotential` and
`calogeroPotentialSeries`, and exact lowest-level coincidence with the six root-string terms,
formalized under standard Lean axioms.

## Main declarations

- `posDiophantineRoots`, `posDiophantinePotential`, `posDiophantineRootsAtLevel`,
  `posDiophantineLevelPotential`, `sigmaPosDiophantineRootsEquiv`,
  `posDiophantineRootsAtLevelZeroEquiv`, `posDiophantineLevelPotential_zero`,
  `posDiophantineLevelPotential_zero_eq_calogeroPotentialTrig`,
  `posDiophantineLevelPotential_zero_eq_calogeroPotentialSeries`,
  `weylRefl_zero_simpleRoot_one`, `weylRefl_zero_simpleRoot_one_notMem_affineRealRoots`,
  `image_weylRefl_zero_affineRealRoots_ne`, `image_weylRefl_zero_affinePosRealRoots_ne`,
  `levelZeroWitness`, `calogeroPotentialTrig_sub_weylRefl_zero`,
  `calogeroPotentialTrig_weylRefl_zero_levelZeroWitness_lt`,
  `calogeroPotentialTrig_weylRefl_zero_levelZeroWitness_ne`,
  `affinePosRootPotential_weylRefl_zero_levelZeroWitness_ne`,
  `posDiophantineLevelPotential_zero_weylRefl_zero_levelZeroWitness_ne`,
  `affineRealRootPotential_weylRefl_zero_levelZeroWitness_ne`,
  `calogeroPotentialSeries_weylRefl_zero_levelZeroWitness_ne`: Diophantine level slices,
  level-$0$ identification, and hyperbolic non-invariance under $\sigma_{-1}$.
- `affLevelRoots`, `affLevelPotential`, `affLevelPotential_eq_rootSpacePotential`,
  `affLevelRoots_zero_eq`, `affLevelRootsZeroEquiv`, `finite_affLevelRoots_zero`,
  `natCard_affLevelRoots_zero`, `affLevelPotential_zero`, `affLevelRoots_succ_eq`,
  `affLevelRootsSuccEquiv`, `affLevelRoots_succ_finite`, `natCard_affLevelRoots_succ`,
  `affLevelRoots_finite`, `a3CalogeroPotential_weylRefl_one_regularConfigExample_ne`,
  `affLevelPotential_zero_weylRefl_one_regularConfigExample_ne`, `sigmaAffLevelRootsEquiv`,
  `hasSum_affLevelPotential_affinePosRootPotential`,
  `tsum_affLevelPotential_eq_affinePosRootPotential`,
  `hasSum_affLevelPotential_posDiophantineLevelPotential_zero`,
  `hasSum_affLevelPotential_calogeroPotentialTrig`,
  `hasSum_affLevelPotential_calogeroPotentialSeries`, `affLevelRoots_zero_eq_rootString_set`,
  `affLevelRoots_zero_eq_image_posRootStringEquiv`,
  `affLevelPotential_zero_eq_rootString_sum`: level-$r$ partition of `affinePosRealRoots`,
  level-$0$ rational $A_3$ reduction and $\sigma_0$ non-invariance, summability over levels,
  and lowest-level root-string coincidence.

## Source correspondence

- `AffineWeyl.tex` (`arXiv:2509.01738`, formalized under
  standard Lean axioms), Section 3 (lines 334–338; line 383, lowest-level
  coincidence).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2509_01738

/-! ### Section 1: Positive Diophantine Sum and Hyperbolic Level-0 Non-Invariance -/

/-- Set of nonnegative integer $5$-tuples `(q₀, r, l, m, n)` satisfying the norm-$2$ Diophantine
equation `diophantineQuad q₀ r l m n = 1`. -/
def posDiophantineRoots : Set (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  {t | diophantineQuad t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 = 1}

/-- Definitional unfolding of `posDiophantineRoots`. -/
theorem posDiophantineRoots_def :
    posDiophantineRoots = {t | diophantineQuad t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 = 1} := by
  rfl

/-- Membership characterization for `posDiophantineRoots`. -/
@[simp, grind =] theorem mem_posDiophantineRoots (t : ℕ × ℕ × ℕ × ℕ × ℕ) :
    t ∈ posDiophantineRoots ↔ diophantineQuad t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 = 1 :=
  Iff.rfl

/-- Explicit positive Diophantine root-sum Calogero potential over `posDiophantineRoots`. -/
noncomputable def posDiophantinePotential (g : ℝ) (q : Fin 6 → ℝ) : ℝ :=
  ∑' t : posDiophantineRoots,
    g / lorentzForm (rootVec t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 t.1.2.2.2.2) q ^ 2

/-- Definitional unfolding of `posDiophantinePotential`. -/
theorem posDiophantinePotential_def (g : ℝ) (q : Fin 6 → ℝ) :
    posDiophantinePotential g q =
      ∑' t : posDiophantineRoots,
        g / lorentzForm (rootVec t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1 t.1.2.2.2.2) q ^ 2 := by
  rfl

/-- Level-`q₀` slice of `posDiophantineRoots` fixing the $\alpha_{-1}$ coefficient at `q₀ : ℕ`. -/
def posDiophantineRootsAtLevel (q₀ : ℕ) : Set (ℕ × ℕ × ℕ × ℕ) :=
  {t | diophantineQuad q₀ t.1 t.2.1 t.2.2.1 t.2.2.2 = 1}

/-- Definitional unfolding of `posDiophantineRootsAtLevel`. -/
theorem posDiophantineRootsAtLevel_def (q₀ : ℕ) :
    posDiophantineRootsAtLevel q₀ = {t | diophantineQuad q₀ t.1 t.2.1 t.2.2.1 t.2.2.2 = 1} := by
  rfl

/-- Membership characterization for `posDiophantineRootsAtLevel`. -/
@[simp, grind =] theorem mem_posDiophantineRootsAtLevel (q₀ : ℕ) (t : ℕ × ℕ × ℕ × ℕ) :
    t ∈ posDiophantineRootsAtLevel q₀ ↔ diophantineQuad q₀ t.1 t.2.1 t.2.2.1 t.2.2.2 = 1 :=
  Iff.rfl

/-- Level-`q₀` potential summed over `posDiophantineRootsAtLevel q₀`. -/
noncomputable def posDiophantineLevelPotential (q₀ : ℕ) (g : ℝ) (q : Fin 6 → ℝ) : ℝ :=
  ∑' t : posDiophantineRootsAtLevel q₀,
    g / lorentzForm (rootVec q₀ t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2) q ^ 2

/-- Definitional unfolding of `posDiophantineLevelPotential`. -/
theorem posDiophantineLevelPotential_def (q₀ : ℕ) (g : ℝ) (q : Fin 6 → ℝ) :
    posDiophantineLevelPotential q₀ g q =
      ∑' t : posDiophantineRootsAtLevel q₀,
        g / lorentzForm (rootVec q₀ t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2) q ^ 2 := by rfl

/-- Partition equivalence `(Σ q₀ : ℕ, posDiophantineRootsAtLevel q₀) ≃ posDiophantineRoots`. -/
def sigmaPosDiophantineRootsEquiv :
    (Σ q₀ : ℕ, posDiophantineRootsAtLevel q₀) ≃ posDiophantineRoots where
  toFun p := ⟨(p.1, p.2.1.1, p.2.1.2.1, p.2.1.2.2.1, p.2.1.2.2.2), p.2.2⟩
  invFun t := ⟨t.1.1, ⟨(t.1.2.1, t.1.2.2.1, t.1.2.2.2.1, t.1.2.2.2.2), t.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Ambient tuple evaluation of `sigmaPosDiophantineRootsEquiv`. -/
@[simp] theorem coe_sigmaPosDiophantineRootsEquiv_apply (q₀ : ℕ)
    (t : posDiophantineRootsAtLevel q₀) :
    (sigmaPosDiophantineRootsEquiv ⟨q₀, t⟩ : ℕ × ℕ × ℕ × ℕ × ℕ) =
      (q₀, t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2) := by rfl

private lemma exists_nat_affRootVec_of_mem_affinePosRealRoots {α : Fin 6 → ℝ}
    (hα : α ∈ affinePosRealRoots) :
    ∃ r l m n : ℕ, α = affRootVec r l m n ∧ diophantineQuad 0 r l m n = 1 := by
  rw [mem_affinePosRealRoots] at hα
  rcases hα with ⟨⟨r, l, m, n, hr, hl, hm, hn, rfl⟩, hnorm⟩
  refine ⟨r.toNat, l.toNat, m.toNat, n.toNat, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg hr, Int.toNat_of_nonneg hl, Int.toNat_of_nonneg hm,
      Int.toNat_of_nonneg hn]
  · rw [Int.toNat_of_nonneg hr, Int.toNat_of_nonneg hl, Int.toNat_of_nonneg hm,
      Int.toNat_of_nonneg hn]
    exact (affRootVec_mem_affineRealRoots_iff r l m n).mp ⟨⟨r, l, m, n, rfl⟩, hnorm⟩

private noncomputable def posDiophantineZeroToAffine (t : posDiophantineRootsAtLevel 0) :
    affinePosRealRoots :=
  ⟨affRootVec t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2, by
    rw [mem_affinePosRealRoots]
    refine ⟨⟨t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2, Int.natCast_nonneg _, Int.natCast_nonneg _,
      Int.natCast_nonneg _, Int.natCast_nonneg _, rfl⟩, ?_⟩
    rw [affRootVec_def, lorentzForm_rootVec_self_eq_two_iff]
    exact t.2⟩

private lemma posDiophantineZeroToAffine_bijective :
    Function.Bijective posDiophantineZeroToAffine := by
  refine ⟨fun t₁ t₂ h ↦ ?_, fun ⟨α, hα⟩ ↦ ?_⟩
  · have hv : affRootVec t₁.1.1 t₁.1.2.1 t₁.1.2.2.1 t₁.1.2.2.2 =
        affRootVec t₂.1.1 t₂.1.2.1 t₂.1.2.2.1 t₂.1.2.2.2 := congrArg Subtype.val h
    obtain ⟨hr, hl, hm, hn⟩ := affRootVec_inj.mp hv
    exact Subtype.ext (Prod.ext (Int.natCast_inj.mp hr) (Prod.ext (Int.natCast_inj.mp hl)
      (Prod.ext (Int.natCast_inj.mp hm) (Int.natCast_inj.mp hn))))
  · obtain ⟨r, l, m, n, rfl, hdio⟩ := exists_nat_affRootVec_of_mem_affinePosRealRoots hα
    exact ⟨⟨(r, l, m, n), hdio⟩, Subtype.ext rfl⟩

/-- Canonical bijection `posDiophantineRootsAtLevel 0 ≃ affinePosRealRoots` identifying the
`q₀ = 0` Diophantine level slice with `affinePosRealRoots`. -/
noncomputable def posDiophantineRootsAtLevelZeroEquiv :
    posDiophantineRootsAtLevel 0 ≃ affinePosRealRoots :=
  Equiv.ofBijective posDiophantineZeroToAffine posDiophantineZeroToAffine_bijective

/-- Ambient vector evaluation of `posDiophantineRootsAtLevelZeroEquiv`. -/
@[simp] theorem coe_posDiophantineRootsAtLevelZeroEquiv_apply
    (t : posDiophantineRootsAtLevel 0) :
    (posDiophantineRootsAtLevelZeroEquiv t : Fin 6 → ℝ) =
      affRootVec t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2 := by rfl

/-- The `q₀ = 0` level potential of the Diophantine sum equals `affinePosRootPotential g q`. -/
theorem posDiophantineLevelPotential_zero (g : ℝ) (q : Fin 6 → ℝ) :
    posDiophantineLevelPotential 0 g q = affinePosRootPotential g q := by
  rw [posDiophantineLevelPotential_def, affinePosRootPotential_def, rootSpacePotential_def,
    ← posDiophantineRootsAtLevelZeroEquiv.tsum_eq]
  refine tsum_congr fun t ↦ ?_
  rw [coe_posDiophantineRootsAtLevelZeroEquiv_apply, affRootVec_def, Nat.cast_zero]

/-- On the regular affine locus with `q 5 ≠ 0`, `posDiophantineLevelPotential 0 g q` equals
`calogeroPotentialTrig g q`. -/
theorem posDiophantineLevelPotential_zero_eq_calogeroPotentialTrig (g : ℝ) {q : Fin 6 → ℝ}
    (hq6 : q 5 ≠ 0) (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) :
    posDiophantineLevelPotential 0 g q = calogeroPotentialTrig g q := by
  rw [posDiophantineLevelPotential_zero, affinePosRootPotential_eq_calogeroPotentialTrig g hq6 hreg]

/-- Whenever `q 5 ≠ 0`, `posDiophantineLevelPotential 0 g q` equals
`calogeroPotentialSeries g q`. -/
theorem posDiophantineLevelPotential_zero_eq_calogeroPotentialSeries (g : ℝ) {q : Fin 6 → ℝ}
    (hq6 : q 5 ≠ 0) : posDiophantineLevelPotential 0 g q = calogeroPotentialSeries g q := by
  rw [posDiophantineLevelPotential_zero, calogeroPotentialSeries_eq_affinePosRootPotential g hq6]

/-- The hyperbolic reflection $\sigma_{-1}$ (`weylRefl 0`) sends `simpleRoot 1` to
`simpleRoot 0 + simpleRoot 1`. -/
theorem weylRefl_zero_simpleRoot_one :
    weylRefl 0 (simpleRoot 1) = simpleRoot 0 + simpleRoot 1 := by
  have h1 : simpleRoot 1 = rootVec 0 1 0 0 0 := by simp [rootVec_eq_linear_comb]
  have h01 : simpleRoot 0 + simpleRoot 1 = rootVec 1 1 0 0 0 := by
    simp [rootVec_eq_linear_comb]
  nth_rw 1 [h1]; rw [weylRefl_zero_rootVec, h01]; norm_num

/-- `weylRefl 0 (simpleRoot 1)` lies in `extRealRoots`. -/
theorem weylRefl_zero_simpleRoot_one_mem_extRealRoots :
    weylRefl 0 (simpleRoot 1) ∈ extRealRoots := by
  have h1 : simpleRoot 1 = rootVec 0 1 0 0 0 := by simp [rootVec_eq_linear_comb]
  rw [h1, weylRefl_zero_rootVec, rootVec_mem_extRealRoots_iff, diophantineQuad_def]
  norm_num

/-- `weylRefl 0 (simpleRoot 1)` does not belong to `affineRealRoots`. -/
theorem weylRefl_zero_simpleRoot_one_notMem_affineRealRoots :
    weylRefl 0 (simpleRoot 1) ∉ affineRealRoots := by
  intro hmem
  rcases (mem_affineRealRoots _).mp hmem with ⟨⟨r, l, m, n, heq⟩, -⟩
  have h5 := congrFun heq 5
  rw [weylRefl_zero_simpleRoot_one] at h5
  simp at h5

/-- `weylRefl 0 (simpleRoot 1)` does not belong to `affinePosRealRoots`. -/
theorem weylRefl_zero_simpleRoot_one_notMem_affinePosRealRoots :
    weylRefl 0 (simpleRoot 1) ∉ affinePosRealRoots := fun h ↦
  weylRefl_zero_simpleRoot_one_notMem_affineRealRoots (affinePosRealRoots_subset_affineRealRoots h)

/-- The hyperbolic simple reflection $\sigma_{-1}$ (`weylRefl 0`) does not preserve
`affineRealRoots`. -/
theorem image_weylRefl_zero_affineRealRoots_ne :
    weylRefl 0 '' affineRealRoots ≠ affineRealRoots := by
  intro heq
  have hmem : weylRefl 0 (simpleRoot 1) ∈ affineRealRoots := by
    rw [← heq]; exact ⟨simpleRoot 1, simpleRoot_succ_mem_affineRealRoots 0, rfl⟩
  exact weylRefl_zero_simpleRoot_one_notMem_affineRealRoots hmem

/-- The hyperbolic simple reflection $\sigma_{-1}$ (`weylRefl 0`) does not preserve
`affinePosRealRoots`. -/
theorem image_weylRefl_zero_affinePosRealRoots_ne :
    weylRefl 0 '' affinePosRealRoots ≠ affinePosRealRoots := by
  intro heq
  have hs1 : simpleRoot 1 ∈ affinePosRealRoots := by
    rw [mem_affinePosRealRoots]
    exact ⟨⟨1, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [affRootVec_def, rootVec_eq_linear_comb]⟩, lorentzForm_simpleRoot_self 1⟩
  have hmem : weylRefl 0 (simpleRoot 1) ∈ affinePosRealRoots := by
    rw [← heq]; exact ⟨simpleRoot 1, hs1, rfl⟩
  exact weylRefl_zero_simpleRoot_one_notMem_affinePosRealRoots hmem

/-- Regular witness `![0, 1/8, 1/4, 3/8, 2, 1]` for non-invariance of the level-0 potential
under $\sigma_{-1}$ (`weylRefl 0`). -/
noncomputable def levelZeroWitness : Fin 6 → ℝ := ![0, 1 / 8, 1 / 4, 3 / 8, 2, 1]

/-- Definitional unfolding of `levelZeroWitness`. -/
theorem levelZeroWitness_def : levelZeroWitness = ![0, 1 / 8, 1 / 4, 3 / 8, 2, 1] := by rfl

/-- The sixth coordinate `levelZeroWitness 5 = 1` is nonzero. -/
theorem levelZeroWitness_five_ne_zero : levelZeroWitness 5 ≠ 0 := by
  simp [levelZeroWitness_def]

/-- The sixth coordinate `(weylRefl 0 levelZeroWitness) 5 = 2` is nonzero. -/
theorem weylRefl_zero_levelZeroWitness_five_ne_zero :
    (weylRefl 0 levelZeroWitness) 5 ≠ 0 := by
  simp [weylRefl_zero_coord, levelZeroWitness_def]

private lemma levelZeroWitness_fin4 (a : Fin 4) :
    levelZeroWitness a.castSucc.castSucc = (a : ℝ) / 8 := by
  fin_cases a <;> simp [levelZeroWitness_def]; norm_num

private lemma levelZeroWitness_sub_bounds {a b : Fin 4} (hab : a < b) :
    -1 < levelZeroWitness a.castSucc.castSucc - levelZeroWitness b.castSucc.castSucc ∧
      levelZeroWitness a.castSucc.castSucc - levelZeroWitness b.castSucc.castSucc < 0 := by
  rw [levelZeroWitness_fin4 a, levelZeroWitness_fin4 b]
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hb3 : (b : ℝ) ≤ 3 := by exact_mod_cast Fin.is_le b
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  constructor <;> linarith

/-- `levelZeroWitness` avoids every affine real root hyperplane. -/
theorem lorentzForm_ne_zero_levelZeroWitness :
    ∀ α ∈ affineRealRoots, lorentzForm α levelZeroWitness ≠ 0 := by
  rw [forall_mem_affineRealRoots_lorentzForm_ne_zero_iff]
  intro a b hab k heq
  have hbound := levelZeroWitness_sub_bounds hab
  have h5 : levelZeroWitness 5 = 1 := by simp [levelZeroWitness_def]
  rw [heq, h5, mul_one] at hbound
  have hk1 : (-1 : ℤ) < k := by exact_mod_cast hbound.1
  have hk2 : k < 0 := by exact_mod_cast hbound.2
  omega

private lemma weylRefl_zero_coord_fin4 (q : Fin 6 → ℝ) (a : Fin 4) :
    (weylRefl 0 q) a.castSucc.castSucc = q a.castSucc.castSucc := by
  fin_cases a <;> simp [weylRefl_zero_coord]

/-- `weylRefl 0 levelZeroWitness` also avoids every affine real root hyperplane. -/
theorem lorentzForm_ne_zero_weylRefl_zero_levelZeroWitness :
    ∀ α ∈ affineRealRoots, lorentzForm α (weylRefl 0 levelZeroWitness) ≠ 0 := by
  rw [forall_mem_affineRealRoots_lorentzForm_ne_zero_iff]
  intro a b hab k heq
  rw [weylRefl_zero_coord_fin4, weylRefl_zero_coord_fin4] at heq
  have h5 : (weylRefl 0 levelZeroWitness) 5 = 2 := by
    simp [weylRefl_zero_coord, levelZeroWitness_def]
  rw [h5] at heq
  have hbound := levelZeroWitness_sub_bounds hab
  rw [heq] at hbound
  have hk_neg : k < 0 := by
    by_contra hk0
    have hk0' : (0 : ℝ) ≤ k := by exact_mod_cast not_lt.mp hk0
    exact not_le_of_gt hbound.2 (mul_nonneg hk0' zero_le_two)
  have hk_le : (k : ℝ) ≤ -1 := by
    have : k ≤ -1 := Int.le_sub_one_of_lt hk_neg
    exact_mod_cast this
  exact absurd hbound.1 (not_lt.mpr (by linarith))

private lemma potPair_weylRefl_zero_of_coord_four_eq {a b : Fin 4} (hab : a ≠ b) {q : Fin 6 → ℝ}
    (hq6 : q 5 ≠ 0) (hq4 : q 4 = 2 * q 5)
    (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) :
    potPair a b (weylRefl 0 q) = 4 * potSin a b q := by
  have ha := weylRefl_zero_coord_fin4 q a
  have hb := weylRefl_zero_coord_fin4 q b
  have h5 : (weylRefl 0 q) 5 = 2 * q 5 := by simp [weylRefl_zero_coord, hq4]
  set θ : ℝ := Real.pi / (2 * (2 * q 5)) * (q a.castSucc.castSucc - q b.castSucc.castSucc)
  have h2θ : 2 * θ = Real.pi / (2 * q 5) * (q a.castSucc.castSucc - q b.castSucc.castSucc) := by
    dsimp only [θ]; ring
  have hsin2 : Real.sin (2 * θ) ≠ 0 := h2θ ▸ sin_arg_ne_zero hab hq6 hreg
  have hprod_ne : Real.sin θ ≠ 0 ∧ Real.cos θ ≠ 0 := by
    rw [Real.sin_two_mul] at hsin2
    exact ⟨fun hs ↦ hsin2 (by simp [hs]), fun hc ↦ hsin2 (by simp [hc])⟩
  rw [potPair_def, potSin_def, potCos_def, potSin_def, ha, hb, h5, ← h2θ]
  change 1 / Real.sin θ ^ 2 + 1 / Real.cos θ ^ 2 = 4 * (1 / Real.sin (2 * θ) ^ 2)
  rw [Real.sin_two_mul]
  have hs := hprod_ne.1
  have hc := hprod_ne.2
  field_simp
  linear_combination 4 * (Real.cos_sq_add_sin_sq θ)

/-- Exact difference formula for `calogeroPotentialTrig g` under $\sigma_{-1}$ (`weylRefl 0`)
whenever `q 4 = 2 * q 5`, `q 5 ≠ 0`, and `q` avoids `affineRealRoots`. -/
theorem calogeroPotentialTrig_sub_weylRefl_zero (g : ℝ) {q : Fin 6 → ℝ}
    (hq6 : q 5 ≠ 0) (hq4 : q 4 = 2 * q 5)
    (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) :
    calogeroPotentialTrig g q - calogeroPotentialTrig g (weylRefl 0 q) =
      Real.pi ^ 2 * g / (4 * q 5 ^ 2) *
        (potCos 0 1 q + potCos 0 2 q + potCos 0 3 q +
          potCos 1 2 q + potCos 1 3 q + potCos 2 3 q) := by
  have h5 : (weylRefl 0 q) 5 = 2 * q 5 := by simp [weylRefl_zero_coord, hq4]
  rw [calogeroPotentialTrig_def, calogeroPotentialTrig_def, h5,
    potPair_weylRefl_zero_of_coord_four_eq (by decide : (0 : Fin 4) ≠ 1) hq6 hq4 hreg,
    potPair_weylRefl_zero_of_coord_four_eq (by decide : (0 : Fin 4) ≠ 2) hq6 hq4 hreg,
    potPair_weylRefl_zero_of_coord_four_eq (by decide : (0 : Fin 4) ≠ 3) hq6 hq4 hreg,
    potPair_weylRefl_zero_of_coord_four_eq (by decide : (1 : Fin 4) ≠ 2) hq6 hq4 hreg,
    potPair_weylRefl_zero_of_coord_four_eq (by decide : (1 : Fin 4) ≠ 3) hq6 hq4 hreg,
    potPair_weylRefl_zero_of_coord_four_eq (by decide : (2 : Fin 4) ≠ 3) hq6 hq4 hreg,
    potPair_def, potPair_def, potPair_def, potPair_def, potPair_def, potPair_def]
  ring

/-- Non-invariance of `calogeroPotentialTrig g` under $\sigma_{-1}$ (`weylRefl 0`) on the
regular witness `levelZeroWitness` (`g > 0`): `calogeroPotentialTrig g (weylRefl 0 q) < ...`. -/
theorem calogeroPotentialTrig_weylRefl_zero_levelZeroWitness_lt {g : ℝ} (hg : 0 < g) :
    calogeroPotentialTrig g (weylRefl 0 levelZeroWitness) <
      calogeroPotentialTrig g levelZeroWitness := by
  have hdiff := calogeroPotentialTrig_sub_weylRefl_zero g levelZeroWitness_five_ne_zero
    (by simp [levelZeroWitness_def]) lorentzForm_ne_zero_levelZeroWitness
  have hpi := Real.pi_pos
  have hq5 := levelZeroWitness_five_ne_zero
  have hreg := lorentzForm_ne_zero_levelZeroWitness
  have hsum : 0 < potCos 0 1 levelZeroWitness + potCos 0 2 levelZeroWitness +
      potCos 0 3 levelZeroWitness + potCos 1 2 levelZeroWitness +
      potCos 1 3 levelZeroWitness + potCos 2 3 levelZeroWitness := by
    linarith [potCos_pos (by decide : (0 : Fin 4) ≠ 1) hq5 hreg,
      potCos_pos (by decide : (0 : Fin 4) ≠ 2) hq5 hreg,
      potCos_pos (by decide : (0 : Fin 4) ≠ 3) hq5 hreg,
      potCos_pos (by decide : (1 : Fin 4) ≠ 2) hq5 hreg,
      potCos_pos (by decide : (1 : Fin 4) ≠ 3) hq5 hreg,
      potCos_pos (by decide : (2 : Fin 4) ≠ 3) hq5 hreg]
  have hpos : 0 < Real.pi ^ 2 * g / (4 * levelZeroWitness 5 ^ 2) *
      (potCos 0 1 levelZeroWitness + potCos 0 2 levelZeroWitness +
        potCos 0 3 levelZeroWitness + potCos 1 2 levelZeroWitness +
        potCos 1 3 levelZeroWitness + potCos 2 3 levelZeroWitness) := by positivity
  linarith

/-- Non-invariance of `calogeroPotentialTrig g` under $\sigma_{-1}$ (`weylRefl 0`) on
`levelZeroWitness` for `0 < g`. -/
theorem calogeroPotentialTrig_weylRefl_zero_levelZeroWitness_ne {g : ℝ} (hg : 0 < g) :
    calogeroPotentialTrig g (weylRefl 0 levelZeroWitness) ≠
      calogeroPotentialTrig g levelZeroWitness :=
  (calogeroPotentialTrig_weylRefl_zero_levelZeroWitness_lt hg).ne

/-- Non-invariance of `affinePosRootPotential g` under $\sigma_{-1}$ (`weylRefl 0`) on
`levelZeroWitness` for `0 < g`. -/
theorem affinePosRootPotential_weylRefl_zero_levelZeroWitness_ne {g : ℝ} (hg : 0 < g) :
    affinePosRootPotential g (weylRefl 0 levelZeroWitness) ≠
      affinePosRootPotential g levelZeroWitness := by
  rw [affinePosRootPotential_eq_calogeroPotentialTrig g weylRefl_zero_levelZeroWitness_five_ne_zero
      lorentzForm_ne_zero_weylRefl_zero_levelZeroWitness,
    affinePosRootPotential_eq_calogeroPotentialTrig g levelZeroWitness_five_ne_zero
      lorentzForm_ne_zero_levelZeroWitness]
  exact calogeroPotentialTrig_weylRefl_zero_levelZeroWitness_ne hg

/-- Non-invariance of `posDiophantineLevelPotential 0 g` under $\sigma_{-1}$ (`weylRefl 0`) on
`levelZeroWitness` for `0 < g`. -/
theorem posDiophantineLevelPotential_zero_weylRefl_zero_levelZeroWitness_ne {g : ℝ}
    (hg : 0 < g) :
    posDiophantineLevelPotential 0 g (weylRefl 0 levelZeroWitness) ≠
      posDiophantineLevelPotential 0 g levelZeroWitness := by
  rw [posDiophantineLevelPotential_zero, posDiophantineLevelPotential_zero]
  exact affinePosRootPotential_weylRefl_zero_levelZeroWitness_ne hg

/-- Non-invariance of `affineRealRootPotential g` under $\sigma_{-1}$ (`weylRefl 0`) on
`levelZeroWitness` for `0 < g`. -/
theorem affineRealRootPotential_weylRefl_zero_levelZeroWitness_ne {g : ℝ} (hg : 0 < g) :
    affineRealRootPotential g (weylRefl 0 levelZeroWitness) ≠
      affineRealRootPotential g levelZeroWitness := by
  rw [affineRealRootPotential_eq_two_mul_affinePosRootPotential,
    affineRealRootPotential_eq_two_mul_affinePosRootPotential]
  exact fun heq ↦ affinePosRootPotential_weylRefl_zero_levelZeroWitness_ne hg (by linarith)

/-- Non-invariance of `calogeroPotentialSeries g` under $\sigma_{-1}$ (`weylRefl 0`) on
`levelZeroWitness` for `0 < g`. -/
theorem calogeroPotentialSeries_weylRefl_zero_levelZeroWitness_ne {g : ℝ} (hg : 0 < g) :
    calogeroPotentialSeries g (weylRefl 0 levelZeroWitness) ≠
      calogeroPotentialSeries g levelZeroWitness := by
  rw [calogeroPotentialSeries_eq_affinePosRootPotential g
      weylRefl_zero_levelZeroWitness_five_ne_zero,
    calogeroPotentialSeries_eq_affinePosRootPotential g levelZeroWitness_five_ne_zero]
  exact affinePosRootPotential_weylRefl_zero_levelZeroWitness_ne hg

/-! ### Section 2: Affine Level-$r$ Decomposition, Lowest-Level Non-Invariance, and Coincidence -/

/-- Level-`r` subset of `affinePosRealRoots` consisting of positive affine real roots whose
$\alpha_0$-coordinate equals `(r : ℤ)`. -/
def affLevelRoots (r : ℕ) : Set (Fin 6 → ℝ) :=
  {α ∈ affinePosRealRoots | ∃ l m n : ℕ, α = affRootVec r l m n}

/-- Definitional unfolding of `affLevelRoots`. -/
theorem affLevelRoots_def (r : ℕ) :
    affLevelRoots r = {α ∈ affinePosRealRoots | ∃ l m n : ℕ, α = affRootVec r l m n} := by rfl

/-- Membership characterization for `affLevelRoots`. -/
@[simp, grind =] theorem mem_affLevelRoots (r : ℕ) (α : Fin 6 → ℝ) :
    α ∈ affLevelRoots r ↔
      α ∈ affinePosRealRoots ∧ ∃ l m n : ℕ, α = affRootVec r l m n := Iff.rfl

/-- Level-`r` potential summed over `affLevelRoots r` with coupling `g`. -/
noncomputable def affLevelPotential (r : ℕ) (g : ℝ) (q : Fin 6 → ℝ) : ℝ :=
  ∑' α : affLevelRoots r, g / lorentzForm (α : Fin 6 → ℝ) q ^ 2

/-- Definitional unfolding of `affLevelPotential`. -/
theorem affLevelPotential_def (r : ℕ) (g : ℝ) (q : Fin 6 → ℝ) :
    affLevelPotential r g q =
      ∑' α : affLevelRoots r, g / lorentzForm (α : Fin 6 → ℝ) q ^ 2 := by rfl

/-- Identification of `affLevelPotential r g q` as `rootSpacePotential (affLevelRoots r)`. -/
theorem affLevelPotential_eq_rootSpacePotential (r : ℕ) (g : ℝ) (q : Fin 6 → ℝ) :
    affLevelPotential r g q = rootSpacePotential (affLevelRoots r) (fun _ ↦ g) q := by
  rw [affLevelPotential_def, rootSpacePotential_def]

private lemma sq_le_two_int {d : ℤ} (h : d ^ 2 ≤ 2) : d = -1 ∨ d = 0 ∨ d = 1 := by
  have : -1 ≤ d ∧ d ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  omega

private lemma affRoot_twelve_cases {r l m n : ℤ} (h : affRootVec r l m n ∈ affineRealRoots) :
    (l - r, m - l, n - m) ∈
      ([(-1, 0, 0), (1, 0, 0), (0, 1, -1), (0, -1, 1), (1, -1, 0), (-1, 1, 0),
        (0, 0, 1), (0, 0, -1), (1, 0, -1), (-1, 0, 1), (0, 1, 0), (0, -1, 0)] :
        List (ℤ × ℤ × ℤ)) := by
  have hq : diophantineQuad 0 r l m n = 1 := (affRootVec_mem_affineRealRoots_iff r l m n).mp h
  set d₀ : ℤ := l - r; set d₁ : ℤ := m - l; set d₂ : ℤ := n - m
  have hsq : d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2 + (-(d₀ + d₁ + d₂)) ^ 2 = 2 := by
    dsimp only [d₀, d₁, d₂]; rw [diophantineQuad_def] at hq; linear_combination 2 * hq
  have hd0 := sq_le_two_int (d := d₀)
    (by nlinarith [sq_nonneg d₁, sq_nonneg d₂, sq_nonneg (-(d₀ + d₁ + d₂))])
  have hd1 := sq_le_two_int (d := d₁)
    (by nlinarith [sq_nonneg d₀, sq_nonneg d₂, sq_nonneg (-(d₀ + d₁ + d₂))])
  have hd2 := sq_le_two_int (d := d₂)
    (by nlinarith [sq_nonneg d₀, sq_nonneg d₁, sq_nonneg (-(d₀ + d₁ + d₂))])
  rcases hd0 with h0 | h0 | h0 <;> rcases hd1 with h1 | h1 | h1 <;>
    rcases hd2 with h2 | h2 | h2 <;> rw [h0, h1, h2] at hsq ⊢ <;> norm_num at hsq <;> decide

private lemma affRootVec_nat_mem_affLevelRoots {r l m n : ℕ}
    (hdio : diophantineQuad 0 r l m n = 1) : affRootVec r l m n ∈ affLevelRoots r := by
  rw [mem_affLevelRoots]
  refine ⟨?_, l, m, n, rfl⟩
  rw [mem_affinePosRealRoots]
  refine ⟨⟨r, l, m, n, Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _,
    Int.natCast_nonneg _, rfl⟩, ?_⟩
  rw [affRootVec_def, lorentzForm_rootVec_self_eq_two_iff]
  exact hdio

private def zeroLevelTuple (k : Fin 6) : ℕ × ℕ × ℕ :=
  match k with
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | 2 => (0, 0, 1)
  | 3 => (1, 1, 0)
  | 4 => (0, 1, 1)
  | 5 => (1, 1, 1)

private lemma zeroLevelTuple_mem (k : Fin 6) :
    let t := zeroLevelTuple k
    affRootVec 0 t.1 t.2.1 t.2.2 ∈ affLevelRoots 0 := by
  refine affRootVec_nat_mem_affLevelRoots ?_
  fin_cases k <;> simp [zeroLevelTuple, diophantineQuad_def]

/-- Exact characterization of `affLevelRoots 0` as the six positive finite $A_3$ roots. -/
theorem affLevelRoots_zero_eq :
    affLevelRoots 0 =
      ({affRootVec 0 1 0 0, affRootVec 0 0 1 0, affRootVec 0 0 0 1,
        affRootVec 0 1 1 0, affRootVec 0 0 1 1, affRootVec 0 1 1 1} : Set (Fin 6 → ℝ)) := by
  ext α
  simp only [mem_affLevelRoots, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hpos, l, m, n, rfl⟩
    have hcases := affRoot_twelve_cases (affinePosRealRoots_subset_affineRealRoots hpos)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      Int.natCast_zero, sub_zero] at hcases
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h <;>
      first
      | omega
      | (left; rw [affRootVec_inj]; omega)
      | (right; left; rw [affRootVec_inj]; omega)
      | (right; right; left; rw [affRootVec_inj]; omega)
      | (right; right; right; left; rw [affRootVec_inj]; omega)
      | (right; right; right; right; left; rw [affRootVec_inj]; omega)
      | (right; right; right; right; right; rw [affRootVec_inj]; omega)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact zeroLevelTuple_mem 0
    · exact zeroLevelTuple_mem 1
    · exact zeroLevelTuple_mem 2
    · exact zeroLevelTuple_mem 3
    · exact zeroLevelTuple_mem 4
    · exact zeroLevelTuple_mem 5

private noncomputable def affLevelRootsZeroFun (k : Fin 6) : affLevelRoots 0 :=
  ⟨affRootVec 0 (zeroLevelTuple k).1 (zeroLevelTuple k).2.1 (zeroLevelTuple k).2.2,
    zeroLevelTuple_mem k⟩

private lemma affLevelRootsZeroFun_bijective : Function.Bijective affLevelRootsZeroFun := by
  refine ⟨fun k₁ k₂ h ↦ ?_, fun ⟨α, hα⟩ ↦ ?_⟩
  · have hv := affRootVec_inj.mp (congrArg Subtype.val h)
    fin_cases k₁ <;> fin_cases k₂ <;> simp [zeroLevelTuple] at hv <;> rfl
  · rw [affLevelRoots_zero_eq] at hα
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hα
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩

/-- Explicit $6$-element equivalence `Fin 6 ≃ affLevelRoots 0`. -/
noncomputable def affLevelRootsZeroEquiv : Fin 6 ≃ affLevelRoots 0 :=
  Equiv.ofBijective affLevelRootsZeroFun affLevelRootsZeroFun_bijective

/-- Ambient-vector evaluation of `affLevelRootsZeroEquiv`. -/
@[simp] theorem coe_affLevelRootsZeroEquiv_apply (k : Fin 6) :
    (affLevelRootsZeroEquiv k : Fin 6 → ℝ) =
      match k with
      | 0 => affRootVec 0 1 0 0
      | 1 => affRootVec 0 0 1 0
      | 2 => affRootVec 0 0 0 1
      | 3 => affRootVec 0 1 1 0
      | 4 => affRootVec 0 0 1 1
      | 5 => affRootVec 0 1 1 1 := by
  fin_cases k <;> rfl

/-- `affLevelRoots 0` is a finite type of cardinality `6`. -/
theorem finite_affLevelRoots_zero : Finite (affLevelRoots 0) :=
  Finite.of_equiv (Fin 6) affLevelRootsZeroEquiv

/-- `Set.Finite` form of `finite_affLevelRoots_zero`. -/
theorem affLevelRoots_zero_finite : (affLevelRoots 0).Finite :=
  Set.finite_coe_iff.mp finite_affLevelRoots_zero

/-- Cardinality `Nat.card (affLevelRoots 0) = 6`. -/
theorem natCard_affLevelRoots_zero : Nat.card (affLevelRoots 0) = 6 := by
  rw [Nat.card_congr affLevelRootsZeroEquiv.symm, Nat.card_fin]

/-- Exact evaluation of `affLevelPotential 0 g q` as `g * a3CalogeroPotential q`. -/
theorem affLevelPotential_zero (g : ℝ) (q : Fin 6 → ℝ) :
    affLevelPotential 0 g q = g * a3CalogeroPotential q := by
  rw [affLevelPotential_def, ← affLevelRootsZeroEquiv.tsum_eq, tsum_fintype, Fin.sum_univ_six]
  simp only [coe_affLevelRootsZeroEquiv_apply, lorentzForm_apply, affRootVec_apply,
    Int.cast_zero, Int.cast_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    a3CalogeroPotential_def]
  ring

/-- Explicit $12$-root tuple `(l, m, n)` enumerating the affine level `r + 1`. -/
@[expose] def succLevelTuple (r : ℕ) (k : Fin 12) : ℕ × ℕ × ℕ :=
  match k with
  | 0 => (r, r, r)
  | 1 => (r + 2, r + 2, r + 2)
  | 2 => (r + 1, r + 2, r + 1)
  | 3 => (r + 1, r, r + 1)
  | 4 => (r + 2, r + 1, r + 1)
  | 5 => (r, r + 1, r + 1)
  | 6 => (r + 1, r + 1, r + 2)
  | 7 => (r + 1, r + 1, r)
  | 8 => (r + 2, r + 2, r + 1)
  | 9 => (r, r, r + 1)
  | 10 => (r + 1, r + 2, r + 2)
  | 11 => (r + 1, r, r)

private lemma succLevelTuple_mem (r : ℕ) (k : Fin 12) :
    let t := succLevelTuple r k
    affRootVec (r + 1) t.1 t.2.1 t.2.2 ∈ affLevelRoots (r + 1) := by
  refine affRootVec_nat_mem_affLevelRoots ?_
  fin_cases k <;> simp [succLevelTuple, diophantineQuad_def] <;> ring

private def decodeSuccLevel (d₀ d₁ d₂ : ℤ) : Fin 12 :=
  if d₀ = -1 ∧ d₁ = 0 ∧ d₂ = 0 then 0
  else if d₀ = 1 ∧ d₁ = 0 ∧ d₂ = 0 then 1
  else if d₀ = 0 ∧ d₁ = 1 ∧ d₂ = -1 then 2
  else if d₀ = 0 ∧ d₁ = -1 ∧ d₂ = 1 then 3
  else if d₀ = 1 ∧ d₁ = -1 ∧ d₂ = 0 then 4
  else if d₀ = -1 ∧ d₁ = 1 ∧ d₂ = 0 then 5
  else if d₀ = 0 ∧ d₁ = 0 ∧ d₂ = 1 then 6
  else if d₀ = 0 ∧ d₁ = 0 ∧ d₂ = -1 then 7
  else if d₀ = 1 ∧ d₁ = 0 ∧ d₂ = -1 then 8
  else if d₀ = -1 ∧ d₁ = 0 ∧ d₂ = 1 then 9
  else if d₀ = 0 ∧ d₁ = 1 ∧ d₂ = 0 then 10
  else 11

private lemma decodeSuccLevel_succLevelTuple (r : ℕ) (k : Fin 12) :
    let t := succLevelTuple r k
    decodeSuccLevel ((t.1 : ℤ) - ((r + 1 : ℕ) : ℤ)) ((t.2.1 : ℤ) - t.1)
      ((t.2.2 : ℤ) - t.2.1) = k := by
  fin_cases k <;> simp [succLevelTuple, decodeSuccLevel]

/-- Exact $12$-root characterization of `affLevelRoots (r + 1)` for every `r : ℕ`. -/
theorem affLevelRoots_succ_eq (r : ℕ) :
    affLevelRoots (r + 1) =
      Set.range (fun k : Fin 12 ↦
        let t := succLevelTuple r k
        affRootVec (r + 1) t.1 t.2.1 t.2.2) := by
  ext α; constructor
  · rintro ⟨hpos, l, m, n, rfl⟩
    have hcases := affRoot_twelve_cases (affinePosRealRoots_subset_affineRealRoots hpos)
    refine ⟨decodeSuccLevel ((l : ℤ) - ((r + 1 : ℕ) : ℤ)) ((m : ℤ) - l) ((n : ℤ) - m), ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Nat.cast_add,
      Nat.cast_one] at hcases
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h <;>
      rcases h with ⟨h0, h1, h2⟩ <;>
      simp [decodeSuccLevel, succLevelTuple, h0, h1, h2, affRootVec_inj] <;> omega
  · rintro ⟨k, rfl⟩; exact succLevelTuple_mem r k

private noncomputable def affLevelRootsSuccFun (r : ℕ) (k : Fin 12) : affLevelRoots (r + 1) :=
  ⟨affRootVec (r + 1) (succLevelTuple r k).1 (succLevelTuple r k).2.1
    (succLevelTuple r k).2.2, succLevelTuple_mem r k⟩

private lemma affLevelRootsSuccFun_bijective (r : ℕ) :
    Function.Bijective (affLevelRootsSuccFun r) := by
  refine ⟨fun k₁ k₂ h ↦ ?_, fun ⟨α, hα⟩ ↦ ?_⟩
  · have hv := affRootVec_inj.mp (congrArg Subtype.val h)
    have h1 := decodeSuccLevel_succLevelTuple r k₁
    have h2 := decodeSuccLevel_succLevelTuple r k₂
    rw [← h1, ← h2]
    congr 1 <;> [exact congrArg (· - ((r + 1 : ℕ) : ℤ)) hv.2.1;
      exact congrArg₂ (· - ·) hv.2.2.1 hv.2.1;
      exact congrArg₂ (· - ·) hv.2.2.2 hv.2.2.1]
  · rw [affLevelRoots_succ_eq] at hα
    rcases hα with ⟨k, rfl⟩
    exact ⟨k, rfl⟩

/-- Explicit $12$-element equivalence `Fin 12 ≃ affLevelRoots (r + 1)` for every `r : ℕ`. -/
noncomputable def affLevelRootsSuccEquiv (r : ℕ) : Fin 12 ≃ affLevelRoots (r + 1) :=
  Equiv.ofBijective (affLevelRootsSuccFun r) (affLevelRootsSuccFun_bijective r)

/-- Ambient-vector evaluation of `affLevelRootsSuccEquiv`. -/
@[simp] theorem coe_affLevelRootsSuccEquiv_apply (r : ℕ) (k : Fin 12) :
    (affLevelRootsSuccEquiv r k : Fin 6 → ℝ) =
      let t := succLevelTuple r k
      affRootVec (r + 1) t.1 t.2.1 t.2.2 := by rfl

/-- `affLevelRoots (r + 1)` is finite for every `r : ℕ`. -/
theorem affLevelRoots_succ_finite (r : ℕ) : Finite (affLevelRoots (r + 1)) :=
  Finite.of_equiv (Fin 12) (affLevelRootsSuccEquiv r)

/-- `Set.Finite` form of `affLevelRoots_succ_finite`. -/
theorem affLevelRoots_succ_set_finite (r : ℕ) : (affLevelRoots (r + 1)).Finite :=
  Set.finite_coe_iff.mp (affLevelRoots_succ_finite r)

/-- Cardinality `Nat.card (affLevelRoots (r + 1)) = 12` for every `r : ℕ`. -/
theorem natCard_affLevelRoots_succ (r : ℕ) : Nat.card (affLevelRoots (r + 1)) = 12 := by
  rw [Nat.card_congr (affLevelRootsSuccEquiv r).symm, Nat.card_fin]

/-- Every level slice `affLevelRoots r` (`r : ℕ`) is finite. -/
theorem affLevelRoots_finite (r : ℕ) : Finite (affLevelRoots r) := by
  cases r with
  | zero => exact finite_affLevelRoots_zero
  | succ r => exact affLevelRoots_succ_finite r

/-- The affine reflection $\sigma_0$ (`weylRefl 1`) maps `simpleRoot 1` outside
`affLevelRoots 0`. -/
theorem weylRefl_one_simpleRoot_one_notMem_affLevelRoots_zero :
    weylRefl 1 (simpleRoot 1) ∉ affLevelRoots 0 := by
  intro hmem
  have hreal : simpleRoot 1 ∈ affineRealRoots := simpleRoot_succ_mem_affineRealRoots 0
  have hpos : simpleRoot 1 ∈ affinePosRealRoots := by
    rw [mem_affinePosRealRoots]
    exact ⟨⟨1, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp [affRootVec_def, rootVec_eq_linear_comb]⟩, lorentzForm_simpleRoot_self 1⟩
  have hnot : -simpleRoot 1 ∉ affinePosRealRoots :=
    ((mem_affinePosRealRoots_xor_neg_mem _ hreal).resolve_right fun h ↦ h.2 hpos).2
  rw [weylRefl_simpleRoot_self] at hmem
  exact hnot hmem.1

/-- `weylRefl 1 (simpleRoot 2)` equals `affRootVec 1 1 0 0` and lies in `affLevelRoots 1`. -/
theorem weylRefl_one_simpleRoot_two_mem_affLevelRoots_one :
    weylRefl 1 (simpleRoot 2) ∈ affLevelRoots 1 := by
  have hs2 : simpleRoot 2 = affRootVec 0 1 0 0 := by simp [affRootVec_def, rootVec_eq_linear_comb]
  rw [hs2, weylRefl_one_affRootVec]
  refine affRootVec_nat_mem_affLevelRoots ?_
  rw [diophantineQuad_def]; norm_num

/-- `weylRefl 1 (simpleRoot 2)` does not lie in `affLevelRoots 0`. -/
theorem weylRefl_one_simpleRoot_two_notMem_affLevelRoots_zero :
    weylRefl 1 (simpleRoot 2) ∉ affLevelRoots 0 := by
  intro hmem
  have h1 := weylRefl_one_simpleRoot_two_mem_affLevelRoots_one
  rcases hmem with ⟨-, l, m, n, heq⟩
  rcases h1 with ⟨-, l', m', n', heq'⟩
  have h4 := congrFun (heq.symm.trans heq') 4
  simp at h4

/-- Lower bound `1 < a3CalogeroPotential regularConfigExample`. -/
theorem a3CalogeroPotential_regularConfigExample_gt_one :
    1 < a3CalogeroPotential regularConfigExample := by
  rw [a3CalogeroPotential_def, regularConfigExample_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Upper bound `a3CalogeroPotential (weylRefl 1 regularConfigExample) < 1`. -/
theorem a3CalogeroPotential_weylRefl_one_regularConfigExample_lt_one :
    a3CalogeroPotential (weylRefl 1 regularConfigExample) < 1 := by
  rw [a3CalogeroPotential_def, weylRefl_one_coord, regularConfigExample_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Lowest-level non-invariance under $\sigma_0$ (`weylRefl 1`):
`a3CalogeroPotential (weylRefl 1 regularConfigExample) ≠ a3CalogeroPotential regularConfigExample`.
-/
theorem a3CalogeroPotential_weylRefl_one_regularConfigExample_ne :
    a3CalogeroPotential (weylRefl 1 regularConfigExample) ≠
      a3CalogeroPotential regularConfigExample :=
  (a3CalogeroPotential_weylRefl_one_regularConfigExample_lt_one.trans
    a3CalogeroPotential_regularConfigExample_gt_one).ne

/-- Lowest-level non-invariance of `affLevelPotential 0 g` under $\sigma_0$ (`weylRefl 1`) on
`regularConfigExample` for `g ≠ 0`. -/
theorem affLevelPotential_zero_weylRefl_one_regularConfigExample_ne {g : ℝ} (hg : g ≠ 0) :
    affLevelPotential 0 g (weylRefl 1 regularConfigExample) ≠
      affLevelPotential 0 g regularConfigExample := by
  rw [affLevelPotential_zero, affLevelPotential_zero]
  intro heq
  exact a3CalogeroPotential_weylRefl_one_regularConfigExample_ne (mul_left_cancel₀ hg heq)

private noncomputable def sigmaAffLevelFun (p : Σ r : ℕ, affLevelRoots r) :
    affinePosRealRoots :=
  ⟨p.2.1, p.2.2.1⟩

private lemma sigmaAffLevelFun_bijective : Function.Bijective sigmaAffLevelFun := by
  refine ⟨fun ⟨r₁, ⟨α₁, h₁⟩⟩ ⟨r₂, ⟨α₂, h₂⟩⟩ h ↦ ?_, fun ⟨α, hα⟩ ↦ ?_⟩
  · have hval : α₁ = α₂ := congrArg Subtype.val h
    rcases h₁ with ⟨_, l₁, m₁, n₁, rfl⟩
    rcases h₂ with ⟨_, l₂, m₂, n₂, heq⟩
    have hr : r₁ = r₂ := by
      have hinj := (affRootVec_inj.mp (hval.trans heq)).1
      exact Int.natCast_inj.mp hinj
    subst hr; congr 1; exact Subtype.ext hval
  · obtain ⟨r, l, m, n, rfl, -⟩ := exists_nat_affRootVec_of_mem_affinePosRealRoots hα
    exact ⟨⟨r, ⟨affRootVec r l m n, hα, l, m, n, rfl⟩⟩, rfl⟩

/-- Partition equivalence `(Σ r : ℕ, affLevelRoots r) ≃ affinePosRealRoots`. -/
noncomputable def sigmaAffLevelRootsEquiv :
    (Σ r : ℕ, affLevelRoots r) ≃ affinePosRealRoots :=
  Equiv.ofBijective sigmaAffLevelFun sigmaAffLevelFun_bijective

/-- Ambient vector evaluation of `sigmaAffLevelRootsEquiv`. -/
@[simp] theorem coe_sigmaAffLevelRootsEquiv_apply (p : Σ r : ℕ, affLevelRoots r) :
    (sigmaAffLevelRootsEquiv p : Fin 6 → ℝ) = (p.2 : Fin 6 → ℝ) := by rfl

/-- Summing the finite level potentials `affLevelPotential r g q` over `r : ℕ` converges to
`affinePosRootPotential g q` whenever `q 5 ≠ 0`. -/
theorem hasSum_affLevelPotential_affinePosRootPotential (g : ℝ) {q : Fin 6 → ℝ}
    (hq6 : q 5 ≠ 0) :
    HasSum (fun r : ℕ ↦ affLevelPotential r g q) (affinePosRootPotential g q) := by
  have hs_pos : Summable fun α : affinePosRealRoots ↦ g / lorentzForm (α : Fin 6 → ℝ) q ^ 2 :=
    summable_affinePosRealRoots g hq6
  have hs_sig : Summable fun p : Σ r : ℕ, affLevelRoots r ↦
      g / lorentzForm (p.2 : Fin 6 → ℝ) q ^ 2 := by
    refine (sigmaAffLevelRootsEquiv.summable_iff).mpr hs_pos |>.congr fun p ↦ ?_
    dsimp only [Function.comp_def]; rw [coe_sigmaAffLevelRootsEquiv_apply]
  have hsum_sig : HasSum (fun p : Σ r : ℕ, affLevelRoots r ↦
      g / lorentzForm (p.2 : Fin 6 → ℝ) q ^ 2) (affinePosRootPotential g q) := by
    rw [affinePosRootPotential_def, rootSpacePotential_def,
      ← sigmaAffLevelRootsEquiv.tsum_eq]
    simpa only [coe_sigmaAffLevelRootsEquiv_apply] using hs_sig.hasSum
  exact hsum_sig.sigma fun r ↦ (hs_sig.sigma_factor r).hasSum

/-- `tsum` form of `hasSum_affLevelPotential_affinePosRootPotential`. -/
theorem tsum_affLevelPotential_eq_affinePosRootPotential (g : ℝ) {q : Fin 6 → ℝ}
    (hq6 : q 5 ≠ 0) :
    ∑' r : ℕ, affLevelPotential r g q = affinePosRootPotential g q :=
  (hasSum_affLevelPotential_affinePosRootPotential g hq6).tsum_eq

/-- Level-sum convergence to `posDiophantineLevelPotential 0 g q` whenever `q 5 ≠ 0`. -/
theorem hasSum_affLevelPotential_posDiophantineLevelPotential_zero (g : ℝ) {q : Fin 6 → ℝ}
    (hq6 : q 5 ≠ 0) :
    HasSum (fun r : ℕ ↦ affLevelPotential r g q) (posDiophantineLevelPotential 0 g q) := by
  rw [posDiophantineLevelPotential_zero]
  exact hasSum_affLevelPotential_affinePosRootPotential g hq6

/-- On the regular affine locus with `q 5 ≠ 0`, the level sum converges to
`calogeroPotentialTrig g q`. -/
theorem hasSum_affLevelPotential_calogeroPotentialTrig (g : ℝ) {q : Fin 6 → ℝ}
    (hq6 : q 5 ≠ 0) (hreg : ∀ α ∈ affineRealRoots, lorentzForm α q ≠ 0) :
    HasSum (fun r : ℕ ↦ affLevelPotential r g q) (calogeroPotentialTrig g q) := by
  rw [← affinePosRootPotential_eq_calogeroPotentialTrig g hq6 hreg]
  exact hasSum_affLevelPotential_affinePosRootPotential g hq6

/-- Level-sum convergence to `calogeroPotentialSeries g q` whenever `q 5 ≠ 0`. -/
theorem hasSum_affLevelPotential_calogeroPotentialSeries (g : ℝ) {q : Fin 6 → ℝ}
    (hq6 : q 5 ≠ 0) :
    HasSum (fun r : ℕ ↦ affLevelPotential r g q) (calogeroPotentialSeries g q) := by
  rw [calogeroPotentialSeries_eq_affinePosRootPotential g hq6]
  exact hasSum_affLevelPotential_affinePosRootPotential g hq6

/-- Matching `posRootStringEquiv (1, 0)` to `rootString 1 0 = affRootVec 0 1 0 0`. -/
@[simp] theorem coe_posRootStringEquiv_one_zero :
    (posRootStringEquiv (1, 0) : Fin 6 → ℝ) = rootString 1 0 :=
  coe_posRootStringEquiv_eq_of_mem (by
    have h0 : rootString 1 0 = affRootVec 0 1 0 0 := by
      simpa using rootString_even_eq_affRootVec 1 0
    rw [h0]; exact (zeroLevelTuple_mem 0).1)

/-- Matching `posRootStringEquiv (2, 0)` to `rootString 2 0 = affRootVec 0 0 1 0`. -/
@[simp] theorem coe_posRootStringEquiv_two_zero :
    (posRootStringEquiv (2, 0) : Fin 6 → ℝ) = rootString 2 0 :=
  coe_posRootStringEquiv_eq_of_mem (by
    have h0 : rootString 2 0 = affRootVec 0 0 1 0 := by
      simpa using rootString_even_eq_affRootVec 2 0
    rw [h0]; exact (zeroLevelTuple_mem 1).1)

/-- Matching `posRootStringEquiv (3, 0)` to `rootString 3 0 = affRootVec 0 0 0 1`. -/
@[simp] theorem coe_posRootStringEquiv_three_zero :
    (posRootStringEquiv (3, 0) : Fin 6 → ℝ) = rootString 3 0 :=
  coe_posRootStringEquiv_eq_of_mem (by
    have h0 : rootString 3 0 = affRootVec 0 0 0 1 := by
      simpa using rootString_even_eq_affRootVec 3 0
    rw [h0]; exact (zeroLevelTuple_mem 2).1)

/-- Matching `posRootStringEquiv (4, 0)` to `rootString 4 0 = affRootVec 0 1 1 0`. -/
@[simp] theorem coe_posRootStringEquiv_four_zero :
    (posRootStringEquiv (4, 0) : Fin 6 → ℝ) = rootString 4 0 :=
  coe_posRootStringEquiv_eq_of_mem (by
    have h0 : rootString 4 0 = affRootVec 0 1 1 0 := by
      simpa using rootString_even_eq_affRootVec 4 0
    rw [h0]; exact (zeroLevelTuple_mem 3).1)

/-- Matching `posRootStringEquiv (5, 0)` to `rootString 5 0 = affRootVec 0 0 1 1`. -/
@[simp] theorem coe_posRootStringEquiv_five_zero :
    (posRootStringEquiv (5, 0) : Fin 6 → ℝ) = rootString 5 0 :=
  coe_posRootStringEquiv_eq_of_mem (by
    have h0 : rootString 5 0 = affRootVec 0 0 1 1 := by
      simpa using rootString_even_eq_affRootVec 5 0
    rw [h0]; exact (zeroLevelTuple_mem 4).1)

/-- Matching `posRootStringEquiv (2, -1)` to `-rootString 2 (-1) = affRootVec 0 1 1 1`. -/
@[simp] theorem coe_posRootStringEquiv_two_neg_one :
    (posRootStringEquiv (2, -1) : Fin 6 → ℝ) = -rootString 2 (-1) :=
  coe_posRootStringEquiv_eq_neg_of_notMem (by
    intro hmem
    have h0 : rootString 2 (-1) = affRootVec 0 (-1) (-1) (-1) := by
      simpa using rootString_odd_eq_affRootVec 2 (-1)
    rw [h0, mem_affinePosRealRoots] at hmem
    rcases hmem.1 with ⟨r, l, m, n, hr, hl, hm, hn, heq⟩
    have hl' := (affRootVec_inj.mp heq).2.1
    omega)

/-- Exact identification of `affLevelRoots 0` with the six root-string terms
`{rootString 1 0, rootString 2 0, rootString 3 0, rootString 4 0, rootString 5 0,
-rootString 2 (-1)}`. -/
theorem affLevelRoots_zero_eq_rootString_set :
    affLevelRoots 0 =
      ({rootString 1 0, rootString 2 0, rootString 3 0,
        rootString 4 0, rootString 5 0, -rootString 2 (-1)} : Set (Fin 6 → ℝ)) := by
  rw [affLevelRoots_zero_eq]
  have h1 : rootString 1 0 = affRootVec 0 1 0 0 := by
    simpa using rootString_even_eq_affRootVec 1 0
  have h2 : rootString 2 0 = affRootVec 0 0 1 0 := by
    simpa using rootString_even_eq_affRootVec 2 0
  have h3 : rootString 3 0 = affRootVec 0 0 0 1 := by
    simpa using rootString_even_eq_affRootVec 3 0
  have h4 : rootString 4 0 = affRootVec 0 1 1 0 := by
    simpa using rootString_even_eq_affRootVec 4 0
  have h5 : rootString 5 0 = affRootVec 0 0 1 1 := by
    simpa using rootString_even_eq_affRootVec 5 0
  have h6 : -rootString 2 (-1) = affRootVec 0 1 1 1 := by
    have hodd : rootString 2 (-1) = affRootVec 0 (-1) (-1) (-1) := by
      simpa using rootString_odd_eq_affRootVec 2 (-1)
    rw [hodd]
    ext j; fin_cases j <;> simp [affRootVec_apply]
  rw [h1, h2, h3, h4, h5, h6]

/-- Exact identification of `affLevelRoots 0` as the `posRootStringEquiv`-image of
`{(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (2, -1)}`. -/
theorem affLevelRoots_zero_eq_image_posRootStringEquiv :
    affLevelRoots 0 =
      Subtype.val ''
        (posRootStringEquiv ''
          ({(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (2, -1)} : Set (Fin 6 × ℤ))) := by
  rw [affLevelRoots_zero_eq_rootString_set]
  ext α
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, exists_exists_and_eq_and]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨(1, 0), Or.inl rfl, coe_posRootStringEquiv_one_zero⟩
    · exact ⟨(2, 0), Or.inr (Or.inl rfl), coe_posRootStringEquiv_two_zero⟩
    · exact ⟨(3, 0), Or.inr (Or.inr (Or.inl rfl)), coe_posRootStringEquiv_three_zero⟩
    · exact ⟨(4, 0), Or.inr (Or.inr (Or.inr (Or.inl rfl))), coe_posRootStringEquiv_four_zero⟩
    · exact ⟨(5, 0), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        coe_posRootStringEquiv_five_zero⟩
    · exact ⟨(2, -1), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
        coe_posRootStringEquiv_two_neg_one⟩
  · rintro ⟨p, hp, rfl⟩
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl coe_posRootStringEquiv_one_zero
    · exact Or.inr (Or.inl coe_posRootStringEquiv_two_zero)
    · exact Or.inr (Or.inr (Or.inl coe_posRootStringEquiv_three_zero))
    · exact Or.inr (Or.inr (Or.inr (Or.inl coe_posRootStringEquiv_four_zero)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl coe_posRootStringEquiv_five_zero))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr coe_posRootStringEquiv_two_neg_one))))

/-- Lowest-level coincidence at the potential level: `affLevelPotential 0 g q` equals the sum of
the six root-string terms at `(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (2, -1)`. -/
theorem affLevelPotential_zero_eq_rootString_sum (g : ℝ) (q : Fin 6 → ℝ) :
    affLevelPotential 0 g q =
      g / lorentzForm (rootString 1 0) q ^ 2 +
        g / lorentzForm (rootString 2 0) q ^ 2 +
        g / lorentzForm (rootString 3 0) q ^ 2 +
        g / lorentzForm (rootString 4 0) q ^ 2 +
        g / lorentzForm (rootString 5 0) q ^ 2 +
        g / lorentzForm (rootString 2 (-1)) q ^ 2 := by
  rw [affLevelPotential_zero, a3CalogeroPotential_def]
  have h1 : lorentzForm (rootString 1 0) q ^ 2 = (q 0 - q 1) ^ 2 := by
    rw [show (0 : ℤ) = 2 * 0 from rfl, lorentzForm_rootString_even]; simp
  have h2 : lorentzForm (rootString 2 0) q ^ 2 = (q 1 - q 2) ^ 2 := by
    rw [show (0 : ℤ) = 2 * 0 from rfl, lorentzForm_rootString_even]; simp
  have h3 : lorentzForm (rootString 3 0) q ^ 2 = (q 2 - q 3) ^ 2 := by
    rw [show (0 : ℤ) = 2 * 0 from rfl, lorentzForm_rootString_even]; simp
  have h4 : lorentzForm (rootString 4 0) q ^ 2 = (q 0 - q 2) ^ 2 := by
    rw [show (0 : ℤ) = 2 * 0 from rfl, lorentzForm_rootString_even]; simp
  have h5 : lorentzForm (rootString 5 0) q ^ 2 = (q 1 - q 3) ^ 2 := by
    rw [show (0 : ℤ) = 2 * 0 from rfl, lorentzForm_rootString_even]; simp
  have h6 : lorentzForm (rootString 2 (-1)) q ^ 2 = (q 0 - q 3) ^ 2 := by
    rw [show (-1 : ℤ) = 2 * (-1) + 1 from rfl, lorentzForm_rootString_odd]
    simp only [Int.cast_neg, Int.cast_one]; ring_nf
  rw [h1, h2, h3, h4, h5, h6]; ring

end Papers.arxiv_2509_01738
