module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Aaron Geary, Robert P.
   Laudone, "Seaweed algebras with restricted part sizes", arXiv:2512.05890v3,
   https://arxiv.org/abs/2512.05890. Original paper copyright (c) 2026 Kassie Archer, Aaron Geary,
   Robert P. Laudone, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2512_05890.AcyclicRecursive
public import Papers.arxiv_2512_05890.Structure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generating Functions and Recurrences for Acyclic Sets `{1, 3}`, `{1, 4}`, `{1, 5}`, `{1, 7}`

Formalization of Theorems 3.6, 3.7, 3.8, and 3.9 from Section 3 (`lines 771–930`) of
Kassie Archer, Aaron Geary, and Robert P. Laudone, *Seaweed algebras with restricted part sizes*
(`arXiv:2512.05890v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_05890.bGF`, `Papers.arxiv_2512_05890.cGF`: bivariate generating functions
  for prefix-constrained counts `b_{n,k}^\ell(\{1, j\})` and `c_{n,k}^\ell(\{1, j\})`.
- General identities `indecompMeanderGF_one_j_eq_add_bGF`, `bGF_self`, `bGF_eq_succ_add`,
  `cGF_ge_half`, and `cGF_lt_half`.
- Theorem 3.6 (`{1, 3}`, `{c, 3c}`): `indecompCount_one_three_rec`,
  `indecompMeanderGF_one_three_mul`, `indecompMeanderGF_one_three_eq`, `meanderGF_one_three_mul`,
  `meanderGF_one_three_eq`, `meanderGF_one_three_scale`, `meanderGF_one_three_scale_eq`.
- Theorem 3.7 (`{1, 4}`, `{c, 4c}`): `indecompCount_one_four_rec`,
  `indecompCount_one_four_rec_int`, `indecompMeanderGF_one_four_mul`,
  `indecompMeanderGF_one_four_eq`, `meanderGF_one_four_mul`, `meanderGF_one_four_eq`,
  `meanderGF_one_four_scale`, `meanderGF_one_four_scale_eq`.
- Theorem 3.8 (`{1, 5}`, `{c, 5c}`): `indecompCount_one_five_rec`,
  `indecompCount_one_five_rec_int`, `indecompMeanderGF_one_five_mul`,
  `indecompMeanderGF_one_five_eq`, `meanderGF_one_five_mul`, `meanderGF_one_five_eq`,
  `meanderGF_one_five_scale`, `meanderGF_one_five_scale_eq`.
- Theorem 3.9 (`{1, 7}`, `{c, 7c}`): `indecompCount_one_seven_rec`,
  `indecompCount_one_seven_rec_int`, `indecompMeanderGF_one_seven_mul`,
  `indecompMeanderGF_one_seven_eq`, `meanderGF_one_seven_mul`, `meanderGF_one_seven_eq`,
  `meanderGF_one_seven_scale`, `meanderGF_one_seven_scale_eq`.
-/

public section

namespace Papers.arxiv_2512_05890

/-! ### Prefix-constrained bivariate generating functions `bGF` and `cGF` -/

/-- Bivariate generating function `B_j^\ell(x, y) = \sum_{n, k \ge 0} b_{n,k}^\ell(\{1, j\})
x^n y^k` in `MvPowerSeries (Fin 2) ℚ`. -/
noncomputable def bGF (j ℓ : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ (bCount j ℓ (d 0) (d 1) : ℚ)

/-- Bivariate generating function `C_j^\ell(x, y) = \sum_{n, k \ge 0} c_{n,k}^\ell(\{1, j\})
x^n y^k` in `MvPowerSeries (Fin 2) ℚ`. -/
noncomputable def cGF (j ℓ : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ (cCount j ℓ (d 0) (d 1) : ℚ)

theorem bGF_def (j ℓ : ℕ) :
    bGF j ℓ = fun d ↦ (bCount j ℓ (d 0) (d 1) : ℚ) := by
  rfl

@[simp]
theorem coeff_bGF (j ℓ : ℕ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (bGF j ℓ) = (bCount j ℓ (d 0) (d 1) : ℚ) := by
  rfl

theorem cGF_def (j ℓ : ℕ) :
    cGF j ℓ = fun d ↦ (cCount j ℓ (d 0) (d 1) : ℚ) := by
  rfl

@[simp]
theorem coeff_cGF (j ℓ : ℕ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (cGF j ℓ) = (cCount j ℓ (d 0) (d 1) : ℚ) := by
  rfl

/-! ### Coefficient and composition helpers -/

private lemma coeff_ofNat_mul (c : ℕ) [c.AtLeastTwo] (d : Fin 2 →₀ ℕ)
    (P : MvPowerSeries (Fin 2) ℚ) :
    MvPowerSeries.coeff d (OfNat.ofNat c * P) =
      (OfNat.ofNat c : ℚ) * MvPowerSeries.coeff d P := by
  rw [show (OfNat.ofNat c : MvPowerSeries (Fin 2) ℚ) = (c : MvPowerSeries (Fin 2) ℚ) from
      (Nat.cast_ofNat (R := MvPowerSeries (Fin 2) ℚ)).symm,
    ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  rfl

private lemma coeff_ofNat_mul_left (c : ℕ) [c.AtLeastTwo] (d : Fin 2 →₀ ℕ)
    (A B : MvPowerSeries (Fin 2) ℚ) :
    MvPowerSeries.coeff d (OfNat.ofNat c * A * B) =
      (OfNat.ofNat c : ℚ) * MvPowerSeries.coeff d (A * B) := by
  rw [mul_assoc, coeff_ofNat_mul]

private lemma coeff_bivDeg_two_mul_gfX_pow_mul_gfY_pow (a b n k : ℕ) :
    MvPowerSeries.coeff (bivDeg n k) (2 * gfX ^ a * gfY ^ b) =
      if n = a ∧ k = b then 2 else 0 := by
  rw [coeff_ofNat_mul_left, coeff_bivDeg_gfX_pow_mul_gfY_pow]
  split_ifs <;> norm_num

private lemma coeff_bivDeg_monomial_indecomp {J : Set ℕ} {a b n k : ℕ} (han : a < n) :
    MvPowerSeries.coeff (bivDeg n k) (gfX ^ a * gfY ^ b * indecompMeanderGF J) =
      (indecompCount J (n - a) (k - b) : ℚ) := by
  rw [coeff_bivDeg_gfX_pow_mul_gfY_pow_mul, coeff_indecompMeanderGF,
    bivDeg_zero_apply, bivDeg_one_apply]
  split_ifs with h
  · rfl
  · have hk : k < b := by omega
    rw [Nat.sub_eq_zero_of_le hk.le, indecompCount_zero_right, Nat.cast_zero]

private lemma coeff_bivDeg_one_eq_zero {m k : ℕ} (hm : 0 < m) :
    MvPowerSeries.coeff (bivDeg m k) (1 : MvPowerSeries (Fin 2) ℚ) = 0 := by
  rw [MvPowerSeries.coeff_one, ite_eq_right_iff]; intro h
  have := congr_arg (fun d : Fin 2 →₀ ℕ ↦ d 0) h; simp at this; omega

private lemma coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero {a b n k : ℕ} (han : a < n) :
    MvPowerSeries.coeff (bivDeg n k) (gfX ^ a * gfY ^ b) = 0 := by
  rw [coeff_bivDeg_gfX_pow_mul_gfY_pow, ite_eq_right_iff]; intro h; omega

private lemma coeff_bivDeg_mul_eq_zero_of_lt {a b D n k : ℕ} {P : MvPowerSeries (Fin 2) ℚ}
    (hn : a + D < n) (hP : ∀ m k', D < m → MvPowerSeries.coeff (bivDeg m k') P = 0) :
    MvPowerSeries.coeff (bivDeg n k) (gfX ^ a * gfY ^ b * P) = 0 := by
  rw [coeff_bivDeg_gfX_pow_mul_gfY_pow_mul]
  split_ifs with h
  · exact hP (n - a) (k - b) (by omega)
  · rfl

private lemma composition_one_eq_single (c : Composition 1) :
    c = Composition.single 1 (by decide) := by
  rcases h : c.blocks with _ | ⟨b, _ | ⟨d, tl⟩⟩
  · have hs := c.blocks_sum; rw [h] at hs; simp only [List.sum_nil] at hs; omega
  · have hs := c.blocks_sum; rw [h] at hs
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    exact Composition.ext (by simp [h, hs])
  · have hb : 0 < b := c.blocks_pos (by rw [h]; simp)
    have hd : 0 < d := c.blocks_pos (by rw [h]; simp)
    have hs := c.blocks_sum; rw [h] at hs; simp only [List.sum_cons] at hs; omega

private lemma blocks_eq_replicate_one_of_sum :
    ∀ {m : ℕ} {L : List ℕ}, (∀ b ∈ L, b = 1) → L.sum = m → L = List.replicate m 1
  | _, [], _, hsum => by simp only [List.sum_nil] at hsum; subst hsum; rfl
  | m, b :: bs, hmem, hsum => by
    have hb : b = 1 := hmem b (by simp)
    subst hb; simp only [List.sum_cons] at hsum
    have hih := blocks_eq_replicate_one_of_sum (m := bs.sum)
      (fun x hx ↦ hmem x (by simp [hx])) rfl
    rw [← hsum, add_comm 1 bs.sum, List.replicate_succ]; exact congrArg (1 :: ·) hih

private lemma hasPartsIn_pair_one_of_lt {j n : ℕ} {c : Composition n} (hnj : n < j)
    (hc : HasPartsIn {1, j} c) : HasPartsIn {1} c := by
  rw [hasPartsIn_iff] at hc ⊢; intro b hb
  rcases hc b hb with rfl | rfl
  · simp
  · have := List.le_sum_of_mem hb; rw [c.blocks_sum] at this; omega

private lemma blocks_eq_single_of_mem {j : ℕ} (hj : 0 < j) {c : Composition j}
    (hmem : j ∈ c.blocks) : c = Composition.single j hj := by
  rcases List.mem_iff_append.mp hmem with ⟨L₁, L₂, hL⟩
  have hs := congr_arg List.sum hL
  rw [c.blocks_sum, List.sum_append, List.sum_cons] at hs
  have hnil₁ : L₁ = [] := by
    rcases L₁ with _ | ⟨x, _⟩
    · rfl
    · have : 0 < x := c.blocks_pos (by rw [hL]; simp)
      simp only [List.sum_cons] at hs; omega
  have hnil₂ : L₂ = [] := by
    rcases L₂ with _ | ⟨x, _⟩
    · rfl
    · have : 0 < x := c.blocks_pos (by rw [hL]; simp)
      simp only [List.sum_cons] at hs; omega
  subst hnil₁; subst hnil₂; exact Composition.ext (by simpa using hL)

private lemma hasPartsIn_pair_eq_single_or_ones {j : ℕ} (hj : 0 < j) {c : Composition j}
    (hc : HasPartsIn {1, j} c) : c = Composition.single j hj ∨ c = Composition.ones j := by
  by_cases hmem : j ∈ c.blocks
  · exact Or.inl (blocks_eq_single_of_mem hj hmem)
  · refine Or.inr (Composition.ext (blocks_eq_replicate_one_of_sum (fun b hb ↦ ?_) c.blocks_sum))
    rcases (hasPartsIn_iff.mp hc) b hb with rfl | rfl
    · rfl
    · exact absurd hb hmem

private lemma blocks_eq_single_of_prefix {j : ℕ} (hj : 0 < j) {c : Composition j}
    (h : [j] <+: c.blocks) : c = Composition.single j hj := by
  rcases h with ⟨rest, hr⟩
  have hs := congr_arg List.sum hr
  rw [List.sum_append, List.sum_singleton, c.blocks_sum] at hs
  rcases rest with _ | ⟨x, _⟩
  · exact Composition.ext (by simpa using hr.symm)
  · have : 0 < x := c.blocks_pos (by rw [← hr]; simp)
    simp only [List.sum_cons] at hs; omega

private lemma blocks_eq_ones_of_prefix {j : ℕ} {c : Composition j}
    (h : List.replicate j 1 <+: c.blocks) : c = Composition.ones j := by
  rcases h with ⟨rest, hr⟩
  have hs := congr_arg List.sum hr
  rw [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, c.blocks_sum] at hs
  rcases rest with _ | ⟨x, _⟩
  · exact Composition.ext (by simpa using hr.symm)
  · have : 0 < x := c.blocks_pos (by rw [← hr]; simp)
    simp only [List.sum_cons] at hs; omega

private lemma mem_partialSums_of_single_prefix {j n : ℕ} {c : Composition n}
    (h : [j] <+: c.blocks) : j ∈ partialSums c := by
  rcases h with ⟨rest, hr⟩
  have hlen : 0 < c.length := by simp [Composition.length, ← hr]
  exact mem_partialSums_iff.mpr ⟨⟨0, hlen⟩, by simp [Composition.sizeUpTo, ← hr]⟩

private lemma mem_partialSums_of_ones_prefix {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) {c : Composition n}
    (h : List.replicate ℓ 1 <+: c.blocks) : ℓ ∈ partialSums c := by
  rcases h with ⟨rest, hr⟩
  have hlen : ℓ ≤ c.length := by simp [Composition.length, ← hr]
  refine mem_partialSums_iff.mpr ⟨⟨ℓ - 1, by omega⟩, ?_⟩
  rw [show ℓ - 1 + 1 = ℓ by omega, Composition.sizeUpTo, ← hr, List.take_left' (by simp),
    List.sum_replicate, smul_eq_mul, mul_one]

private lemma mem_partialSums_append {a b x : ℕ} (c₁ : Composition a) (c₂ : Composition b) :
    x ∈ partialSums (c₁.append c₂) ↔
      x ∈ partialSums c₁ ∨ ∃ y ∈ partialSums c₂, x = a + y := by
  have hsz (k : ℕ) : (c₁.append c₂).sizeUpTo k =
      if k ≤ c₁.length then c₁.sizeUpTo k else a + c₂.sizeUpTo (k - c₁.length) := by
    rw [Composition.sizeUpTo, Composition.append_blocks]; split_ifs with hk
    · rw [List.take_append_of_le_length hk]; rfl
    · rw [List.take_append, List.take_of_length_le (by dsimp [Composition.length] at hk; omega),
        List.sum_append, c₁.blocks_sum]; rfl
  simp only [mem_partialSums_iff]; refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
  · subst hi; rw [hsz]; split_ifs with hi
    · exact Or.inl ⟨⟨i.val, by omega⟩, rfl⟩
    · refine Or.inr ⟨_, ⟨⟨i.val - c₁.length, ?_⟩, rfl⟩, by congr 2; dsimp; omega⟩
      have := i.isLt; simp [Composition.length, Composition.append_blocks] at *; omega
  · rintro (⟨i, rfl⟩ | ⟨y, ⟨j, rfl⟩, rfl⟩)
    · exact ⟨⟨i.val, by simp [Composition.length, Composition.append_blocks]; omega⟩,
        by rw [hsz, ite_eq_left_iff.mpr (by dsimp; omega)]⟩
    · exact ⟨⟨c₁.length + j.val, by simp [Composition.length, Composition.append_blocks]⟩,
        by rw [hsz, ite_eq_right_iff.mpr (by dsimp; omega)]; congr 2; dsimp; omega⟩

private lemma meanderIndex_single_single {j : ℕ} (hj : 0 < j) :
    (⟨Composition.single j hj, Composition.single j hj⟩ : Meander j).meanderIndex = j := by
  let M₁ : Meander 1 := ⟨Composition.single 1 (by decide), Composition.single 1 (by decide)⟩
  have h1 : M₁.meanderIndex = 1 := by rw [M₁.meanderIndex_eq_compIndex]; decide
  have heq : (⟨Composition.single j hj, Composition.single j hj⟩ : Meander j) =
      (M₁.inflate j hj).cast (Nat.mul_one j) := by
    ext1 <;> apply Composition.ext <;> simp [M₁]
  rw [heq, Meander.meanderIndex_cast, Meander.meanderIndex_inflate, h1, Nat.mul_one]

private lemma single_ones_meanderIndex {j : ℕ} (hj : 0 < j) :
    (⟨Composition.single j hj, Composition.ones j⟩ : Meander j).meanderIndex = (j + 1) / 2 := by
  set P : Meander j := ⟨Composition.single j hj, Composition.ones j⟩
  have hAcyc : P.IsAcyclic := P.isAcyclic_iff_forall_path.mpr fun C ↦ by
    rcases C.nonempty_supp with ⟨v, hv⟩
    refine (P.isPathComponent_def C).mpr ⟨v, hv, Or.inr ?_⟩
    rw [Meander.lowerArc_def, show P.lower = Composition.ones j from rfl, compArcPerm_ones]; rfl
  have h2 := two_mul_meanderIndex_of_isAcyclic hAcyc
  change 2 * P.meanderIndex =
    oddPartsCount (Composition.single j hj) + oddPartsCount (Composition.ones j) at h2
  rw [oddPartsCount_single hj, oddPartsCount_ones] at h2; omega

private lemma cMeanders_eq_empty_of_lt {j ℓ n : ℕ} (hn : n < j + ℓ) : cMeanders j ℓ n = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun M hM ↦ by
    rcases (mem_cMeanders_iff_blocks.mp hM).2.2 with ⟨_, ⟨rest, hr⟩⟩ | ⟨_, ⟨rest, hr⟩⟩
    · have hs := congr_arg List.sum hr
      simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, List.sum_singleton,
        M.lower.blocks_sum] at hs
      omega
    · have hs := congr_arg List.sum hr
      simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, List.sum_singleton,
        M.upper.blocks_sum] at hs
      omega

private lemma pair_one_scale_eq (j : ℕ) {c : ℕ} (hc : 1 ≤ c) :
    meanderGF {c, j * c} = MvPowerSeries.subst
      (fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c) (meanderGF {1, j}) := by
  rw [show ({c, j * c} : Set ℕ) = scalePartSet c {1, j} from by ext x; simp [Nat.mul_comm],
    meanderGF_scalePartSet (by omega)]

private lemma pair_one_scale_subst_rw (j : ℕ) {c : ℕ} (hc : 1 ≤ c)
    {P Q : MvPowerSeries (Fin 2) ℚ} (h : meanderGF {1, j} * Q = P)
    (hQ : MvPowerSeries.constantCoeff Q ≠ 0) :
    meanderGF {c, j * c} =
      (MvPowerSeries.substAlgHom (MvPowerSeries.HasSubst.X_pow (by omega : c ≠ 0) :
        MvPowerSeries.HasSubst
          (fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c))) P *
      (MvPowerSeries.substAlgHom (MvPowerSeries.HasSubst.X_pow (by omega : c ≠ 0) :
        MvPowerSeries.HasSubst
          (fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c)) Q)⁻¹ := by
  rw [pair_one_scale_eq j hc, substPow_inv_eq (by omega) h hQ]
  simp only [MvPowerSeries.coe_substAlgHom]

/-! ### Five general generating-function identities -/

/-- Relation between `I_{\{1,j\}}(x, y)` and `B_j^1(x, y)` for `j ≥ 2`:
`I_{\{1,j\}}(x, y) = xy + x^j y^j + B_j^1(x, y)`. -/
theorem indecompMeanderGF_one_j_eq_add_bGF {j : ℕ} (hj : 2 ≤ j) :
    indecompMeanderGF {1, j} = gfX * gfY + gfX ^ j * gfY ^ j + bGF j 1 := by
  classical
  have hj0 : 0 < j := by omega
  apply ext_bivDeg; intro n k
  rw [map_add, map_add, coeff_indecompMeanderGF, coeff_bGF, bivDeg_zero_apply, bivDeg_one_apply,
    show gfX * gfY = gfX ^ 1 * gfY ^ 1 by ring, coeff_bivDeg_gfX_pow_mul_gfY_pow,
    coeff_bivDeg_gfX_pow_mul_gfY_pow]
  rcases lt_trichotomy n j with hlt | hnj | hgt
  · rw [bCount_eq_zero_of_lt hlt, Nat.cast_zero, add_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · rw [indecompCount_zero_left]; simp [show 0 ≠ j by omega]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn1) with rfl | hn2
      · let M₁ : Meander 1 := ⟨Composition.single 1 (by decide), Composition.single 1 (by decide)⟩
        have hM₁ : restrictedIndecompMeanders {1, j} 1 = {M₁} := by
          ext M; simp only [mem_restrictedIndecompMeanders_iff, Finset.mem_singleton]
          refine ⟨fun _ ↦ Meander.ext (composition_one_eq_single M.upper)
              (composition_one_eq_single M.lower), fun h ↦ h ▸ ⟨?_, ?_⟩⟩
          · rw [Meander.isIndecomposable_iff_inter_partialSums le_rfl]
            ext x; simp [M₁]
          · simp [M₁, Meander.hasPartsIn_iff]
        have hi1 : M₁.meanderIndex = 1 := meanderIndex_single_single (by decide)
        rw [indecompCount_def, hM₁, Finset.filter_singleton, hi1]
        by_cases hk : k = 1
        · subst hk; simp [show (1 : ℕ) ≠ j by omega]
        · simp [hk, show (1 : ℕ) ≠ k by omega, show (1 : ℕ) ≠ j by omega]
      · have hempty : restrictedIndecompMeanders {1, j} n = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro M hM
          rw [mem_restrictedIndecompMeanders_iff, Meander.hasPartsIn_iff] at hM
          have hM1 : M ∈ restrictedIndecompMeanders {1} n :=
            mem_restrictedIndecompMeanders_iff.mpr ⟨hM.1, Meander.hasPartsIn_iff.mpr
              ⟨hasPartsIn_pair_one_of_lt hlt hM.2.1, hasPartsIn_pair_one_of_lt hlt hM.2.2⟩⟩
          rw [restrictedIndecompMeanders_singleton_one hn2] at hM1; simp at hM1
        rw [indecompCount_def, hempty]; simp [show n ≠ 1 by omega, show n ≠ j by omega]
  · subst n
    let M₀ : Meander j := ⟨Composition.single j hj0, Composition.single j hj0⟩
    have hM₀_not : M₀ ∉ bMeanders j 1 j := by
      intro hmem; rcases (mem_bMeanders_iff_blocks.mp hmem).2.2 with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
        · rcases h1 with ⟨_, hr⟩; simp [M₀] at hr; omega
    have hsplit : restrictedIndecompMeanders {1, j} j = insert M₀ (bMeanders j 1 j) := by
      ext M; simp only [Finset.mem_insert, mem_restrictedIndecompMeanders_iff,
        mem_bMeanders_iff_blocks]
      refine ⟨fun ⟨hInd, hparts⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hparts' := Meander.hasPartsIn_iff.mp hparts
        have hrep : List.replicate 1 1 <+: (Composition.ones j).blocks :=
          ⟨List.replicate (j - 1) 1, by
            rw [Composition.ones_blocks, ← List.replicate_add, show 1 + (j - 1) = j by omega]⟩
        rcases hasPartsIn_pair_eq_single_or_ones hj0 hparts'.1 with hu | hu <;>
          rcases hasPartsIn_pair_eq_single_or_ones hj0 hparts'.2 with hl | hl
        · exact Or.inl (Meander.ext hu hl)
        · exact Or.inr ⟨hInd, hparts, Or.inl ⟨by simp [hu], hl ▸ hrep⟩⟩
        · exact Or.inr ⟨hInd, hparts, Or.inr ⟨by simp [hl], hu ▸ hrep⟩⟩
        · exfalso
          have hM1 : M ∈ restrictedIndecompMeanders {1} j :=
            mem_restrictedIndecompMeanders_iff.mpr
              ⟨hInd, Meander.hasPartsIn_iff.mpr ⟨by simp [hu], by simp [hl]⟩⟩
          rw [restrictedIndecompMeanders_singleton_one hj] at hM1; simp at hM1
      · rcases h with rfl | ⟨hInd, hparts, _⟩
        · exact ⟨(Meander.isIndecomposable_iff_inter_partialSums (by omega)).mpr (by simp [M₀]),
            by simp [M₀, Meander.hasPartsIn_iff]⟩
        · exact ⟨hInd, hparts⟩
    have hi0 : M₀.meanderIndex = j := meanderIndex_single_single hj0
    rw [indecompCount_def, hsplit, Finset.filter_insert, hi0]
    by_cases hk : j = k
    · subst k
      have hnot : M₀ ∉ (bMeanders j 1 j).filter (fun M ↦ M.meanderIndex = j) :=
        fun hmem ↦ hM₀_not (Finset.mem_filter.mp hmem).1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.card_insert_of_notMem hnot,
        ← bCount_def]
      simp [show j ≠ 1 by omega]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), ← bCount_def]
      simp [Ne.symm hk, show j ≠ 1 by omega]
  · rw [indecompCount_one_j_eq_bCount_one hj hgt k]
    simp [show n ≠ 1 by omega, show n ≠ j by omega]

/-- Base identity `B_j^j(x, y) = 2 x^j y^{(j + 1) / 2}` for `j ≥ 2`. -/
theorem bGF_self {j : ℕ} (hj : 2 ≤ j) :
    bGF j j = 2 * gfX ^ j * gfY ^ ((j + 1) / 2) := by
  classical
  have hj0 : 0 < j := by omega
  apply ext_bivDeg; intro n k
  rw [coeff_bGF, bivDeg_zero_apply, bivDeg_one_apply, coeff_bivDeg_two_mul_gfX_pow_mul_gfY_pow]
  rcases lt_trichotomy n j with hlt | hnj | hgt
  · rw [bCount_eq_zero_of_lt hlt]; simp [show n ≠ j by omega]
  · subst n
    let P : Meander j := ⟨Composition.single j hj0, Composition.ones j⟩
    have hPne : P ≠ P.swap := fun h ↦ by
      have hb := congr_arg (fun M : Meander j ↦ M.upper.blocks.length) h
      simp [P] at hb; omega
    have hPmem : P ∈ bMeanders j j j := by
      rw [mem_bMeanders_iff_blocks]
      refine ⟨(Meander.isIndecomposable_iff_inter_partialSums (by omega)).mpr ?_,
        by simp [P, Meander.hasPartsIn_iff], Or.inl ⟨by simp [P], by simp [P]⟩⟩
      ext x; simp [P, Finset.mem_inter, Finset.mem_singleton, Finset.mem_Icc]; omega
    have hB : bMeanders j j j = {P, P.swap} := by
      ext M; simp only [Finset.mem_insert, Finset.mem_singleton, mem_bMeanders_iff_blocks]
      refine ⟨fun ⟨_, _, h⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases h with ⟨hu, hl⟩ | ⟨hl, hu⟩
        · exact Or.inl (Meander.ext (blocks_eq_single_of_prefix hj0 hu)
            (blocks_eq_ones_of_prefix hl))
        · exact Or.inr (Meander.ext (blocks_eq_ones_of_prefix hu)
            (blocks_eq_single_of_prefix hj0 hl))
      · rcases h with rfl | rfl
        · exact mem_bMeanders_iff_blocks.mp hPmem
        · have := mem_bMeanders_iff_blocks.mp hPmem
          exact ⟨(Meander.isIndecomposable_swap_iff _).mpr this.1,
            Meander.hasPartsIn_swap_iff.mpr this.2.1, this.2.2.symm⟩
    have hiP : P.meanderIndex = (j + 1) / 2 := single_ones_meanderIndex hj0
    rw [bCount_def, hB, Finset.filter_insert, Finset.filter_singleton, Meander.meanderIndex_swap,
      hiP]
    by_cases hk : (j + 1) / 2 = k
    · simp [hk, Finset.card_pair hPne]
    · simp [hk, Ne.symm hk]
  · have hempty : bMeanders j j n = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro M hM
      rcases mem_bMeanders_iff_blocks.mp hM with ⟨hInd, _, h⟩
      have hm : j ∈ partialSums M.upper ∩ partialSums M.lower := by
        rcases h with ⟨hu, hl⟩ | ⟨hl, hu⟩
        · exact Finset.mem_inter.mpr
            ⟨mem_partialSums_of_single_prefix hu, mem_partialSums_of_ones_prefix hj0 hl⟩
        · exact Finset.mem_inter.mpr
            ⟨mem_partialSums_of_ones_prefix hj0 hu, mem_partialSums_of_single_prefix hl⟩
      rw [(M.isIndecomposable_iff_inter_partialSums (by omega)).mp hInd,
        Finset.mem_singleton] at hm
      omega
    rw [bCount_def, hempty]; simp [show n ≠ j by omega]

/-- Generating-function form of Recursion 2: for `2 ≤ j` and `1 ≤ ℓ < j`,
`B_j^\ell(x, y) = B_j^{\ell + 1}(x, y) + C_j^\ell(x, y)`. -/
theorem bGF_eq_succ_add {j ℓ : ℕ} (hj : 2 ≤ j) (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ < j) :
    bGF j ℓ = bGF j (ℓ + 1) + cGF j ℓ := by
  apply ext_bivDeg; intro n k
  simp only [map_add, coeff_bGF, coeff_cGF, bivDeg_zero_apply, bivDeg_one_apply]
  exact_mod_cast bCount_eq_succ_add hj hℓ1 hℓj n k

/-- Generating-function form of Recursion 3: for `2 ≤ j` and `j / 2 ≤ ℓ < j`,
`C_j^\ell(x, y) = x^\ell y^{\ell - \lfloor j/2 \rfloor} B_j^{j - \ell}(x, y)`. -/
theorem cGF_ge_half {j ℓ : ℕ} (hj : 2 ≤ j) (hℓhalf : j / 2 ≤ ℓ) (hℓj : ℓ < j) :
    cGF j ℓ = gfX ^ ℓ * gfY ^ (ℓ - j / 2) * bGF j (j - ℓ) := by
  apply ext_bivDeg; intro n k
  rw [coeff_cGF, bivDeg_zero_apply, bivDeg_one_apply, coeff_bivDeg_gfX_pow_mul_gfY_pow_mul,
    coeff_bGF, bivDeg_zero_apply, bivDeg_one_apply]
  by_cases hjn : j + ℓ ≤ n
  · rw [cCount_ge_half_eq hj hℓhalf hℓj hjn k]
    split_ifs with h
    · rw [show k + j / 2 - ℓ = k - (ℓ - j / 2) by omega]
    · have hk : k < ℓ - j / 2 := by omega
      rw [show k + j / 2 - ℓ = 0 by omega, bCount_eq_zero_of_zero (by omega)]; rfl
  · have hc0 : cCount j ℓ n k = 0 := by
      classical rw [cCount_def, cMeanders_eq_empty_of_lt (by omega)]; simp
    rw [hc0, Nat.cast_zero]
    split_ifs with h
    · rw [bCount_eq_zero_of_lt (by omega)]; rfl
    · rfl

/-- Generating-function form of Recursion 4: for acyclic `{1, j}` and `1 ≤ ℓ < j / 2`,
`C_j^\ell(x, y) = 2 x^{j+\ell} y^{\ell + j \% 2} +
\sum_{i=1}^\ell x^{j+\ell-i} y^{\ell + j \% 2 - i} B_j^i(x, y)`. -/
theorem cGF_lt_half {j ℓ : ℕ} (hAcyc : IsAcyclicSet ({1, j} : Set ℕ)) (hℓ1 : 1 ≤ ℓ)
    (hℓj : ℓ < j / 2) :
    cGF j ℓ = 2 * gfX ^ (j + ℓ) * gfY ^ (ℓ + j % 2) +
      ∑ i ∈ Finset.Icc 1 ℓ, gfX ^ (j + ℓ - i) * gfY ^ (ℓ + j % 2 - i) * bGF j i := by
  classical
  have hj : 2 ≤ j := by omega
  have hj0 : 0 < j := by omega
  apply ext_bivDeg; intro n k
  rw [map_add, map_sum, coeff_cGF, bivDeg_zero_apply, bivDeg_one_apply,
    coeff_bivDeg_two_mul_gfX_pow_mul_gfY_pow]
  simp_rw [coeff_bivDeg_gfX_pow_mul_gfY_pow_mul, coeff_bGF, bivDeg_zero_apply, bivDeg_one_apply]
  rcases lt_trichotomy n (j + ℓ) with hlt | rfl | hgt
  · have hc0 : cCount j ℓ n k = 0 := by rw [cCount_def, cMeanders_eq_empty_of_lt hlt]; simp
    rw [hc0, Nat.cast_zero, ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add]
    symm; refine Finset.sum_eq_zero fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
    split_ifs with h
    · rw [bCount_eq_zero_of_lt (by omega)]; rfl
    · rfl
  · let Q : Meander (j + ℓ) :=
      ⟨(Composition.single j hj0).append (.ones ℓ),
        ((Composition.ones ℓ).append (.single j hj0)).cast (Nat.add_comm ℓ j)⟩
    have hQ_mem_ind : Q ∈ restrictedIndecompMeanders {1, j} (j + ℓ) := by
      rw [mem_restrictedIndecompMeanders_iff,
        Meander.isIndecomposable_iff_inter_partialSums (by omega), Meander.hasPartsIn_iff]
      refine ⟨?_, by simp [Q, hasPartsIn_append_iff]⟩
      ext x; simp only [Q, partialSums_cast, mem_partialSums_append, partialSums_single,
        partialSums_ones, Finset.mem_inter, Finset.mem_singleton, Finset.mem_Icc]
      refine ⟨fun ⟨hxU, hxL⟩ ↦ ?_, fun h ↦ h ▸ ⟨Or.inr ⟨ℓ, ⟨hℓ1, le_rfl⟩, rfl⟩,
        Or.inr ⟨j, rfl, (Nat.add_comm ℓ j).symm⟩⟩⟩
      rcases hxU with rfl | ⟨y, ⟨_, _⟩, rfl⟩ <;> rcases hxL with ⟨_, _⟩ | ⟨z, rfl, _⟩ <;> omega
    have hQ_cyc : Q.IsAcyclic :=
      hAcyc.2 (j + ℓ) (fun m hm ↦ by rcases hm with rfl | rfl <;> omega) Q hQ_mem_ind
    have hiQ : Q.meanderIndex = ℓ + j % 2 := by
      have h2 := two_mul_meanderIndex_of_isAcyclic hQ_cyc
      change 2 * Q.meanderIndex =
        oddPartsCount ((Composition.single j hj0).append (.ones ℓ)) +
        oddPartsCount (((Composition.ones ℓ).append (.single j hj0)).cast (Nat.add_comm ℓ j)) at h2
      simp only [oddPartsCount_cast, oddPartsCount_append, oddPartsCount_single hj0,
        oddPartsCount_ones] at h2
      omega
    have hQne : Q ≠ Q.swap := fun h ↦ by
      have hb := congr_arg (fun M : Meander (j + ℓ) ↦ M.upper.blocks.headD 0) h
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0) with ⟨m, hm⟩
      simp [Q, Composition.append_blocks, hm, List.replicate_succ] at hb
      omega
    have hQ_mem : Q ∈ cMeanders j ℓ (j + ℓ) := by
      rw [mem_cMeanders_iff_blocks]
      have hp := mem_restrictedIndecompMeanders_iff.mp hQ_mem_ind
      exact ⟨hp.1, hp.2, Or.inl ⟨by simp [Q, Composition.append_blocks],
        by simp [Q, Composition.append_blocks]⟩⟩
    have hc_eq : cMeanders j ℓ (j + ℓ) = {Q, Q.swap} := by
      ext M; simp only [Finset.mem_insert, Finset.mem_singleton, mem_cMeanders_iff_blocks]
      refine ⟨fun ⟨_, hparts, h⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hparts' := Meander.hasPartsIn_iff.mp hparts
        have hstep : ∀ {M' : Meander (j + ℓ)}, HasPartsIn {1, j} M'.upper →
            [j] <+: M'.upper.blocks → List.replicate ℓ 1 ++ [j] <+: M'.lower.blocks →
            M' = Q := by
          intro M' hMu ⟨rest₁, hr₁⟩ ⟨rest₂, hr₂⟩
          have hs₁ := congr_arg List.sum hr₁
          simp only [List.sum_append, List.sum_singleton, M'.upper.blocks_sum] at hs₁
          have hs₂ := congr_arg List.sum hr₂
          simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one,
            List.sum_singleton, M'.lower.blocks_sum] at hs₂
          have hr₁_eq : rest₁ = List.replicate ℓ 1 :=
            blocks_eq_replicate_one_of_sum (fun b hb ↦ by
              rcases (hasPartsIn_iff.mp hMu) b (by rw [← hr₁]; simp [hb]) with rfl | rfl
              · rfl
              · have := List.le_sum_of_mem hb; omega) (by omega)
          have hr₂_eq : rest₂ = [] := by
            rcases rest₂ with _ | ⟨x, _⟩
            · rfl
            · have : 0 < x := M'.lower.blocks_pos (by rw [← hr₂]; simp)
              simp only [List.sum_cons] at hs₂; omega
          ext1 <;> apply Composition.ext <;>
            simp [Q, Composition.append_blocks, ← hr₁, ← hr₂, hr₁_eq, hr₂_eq]
        rcases h with ⟨hu, hl⟩ | ⟨hl, hu⟩
        · exact Or.inl (hstep hparts'.1 hu hl)
        · exact Or.inr
            (by simpa using congr_arg Meander.swap (hstep (M' := M.swap) hparts'.2 hl hu))
      · rcases h with rfl | rfl
        · exact mem_cMeanders_iff_blocks.mp hQ_mem
        · have := mem_cMeanders_iff_blocks.mp hQ_mem
          exact ⟨(Meander.isIndecomposable_swap_iff _).mpr this.1,
            Meander.hasPartsIn_swap_iff.mpr this.2.1, this.2.2.symm⟩
    have hsum0 : ∑ i ∈ Finset.Icc 1 ℓ, (if j + ℓ - i ≤ j + ℓ ∧ ℓ + j % 2 - i ≤ k then
        (bCount j i (j + ℓ - (j + ℓ - i)) (k - (ℓ + j % 2 - i)) : ℚ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
      split_ifs with h
      · rw [show j + ℓ - (j + ℓ - i) = i by omega, bCount_eq_zero_of_lt (by omega)]; rfl
      · rfl
    rw [hsum0, add_zero, cCount_def, hc_eq, Finset.filter_insert, Finset.filter_singleton,
      Meander.meanderIndex_swap, hiQ]
    by_cases hk : ℓ + j % 2 = k
    · simp [hk, Finset.card_pair hQne]
    · simp [hk, Ne.symm hk]
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add,
      cCount_lt_half_eq_sum hAcyc hℓ1 hℓj hgt k]
    push_cast; refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
    split_ifs with h
    · rw [show n - (j + ℓ - i) = n - j - ℓ + i by omega,
        show k + i - (ℓ + j % 2) = k - (ℓ + j % 2 - i) by omega]
    · have hk : k < ℓ + j % 2 - i := by omega
      rw [show k + i - (ℓ + j % 2) = 0 by omega, bCount_eq_zero_of_zero (by omega)]; rfl

/-! ### Theorem 3.6: Enumeration for `{1, 3}` and `{c, 3c}` -/

private lemma bGF_one_three_mul :
    bGF 3 1 * (1 - gfX ^ 2 * gfY - gfX ^ 3 * gfY) = 2 * gfX ^ 3 * gfY ^ 2 * (1 + gfX) := by
  have hb3 : bGF 3 3 = 2 * gfX ^ 3 * gfY ^ 2 := by simpa using bGF_self (j := 3) (by decide)
  have hb1 : bGF 3 1 = bGF 3 2 + cGF 3 1 := bGF_eq_succ_add (by decide) (by decide) (by decide)
  have hb2 : bGF 3 2 = bGF 3 3 + cGF 3 2 := bGF_eq_succ_add (by decide) (by decide) (by decide)
  have hc2 : cGF 3 2 = gfX ^ 2 * gfY * bGF 3 1 := by
    simpa using cGF_ge_half (j := 3) (ℓ := 2) (by decide) (by decide) (by decide)
  have hc1 : cGF 3 1 = gfX * bGF 3 2 := by
    simpa using cGF_ge_half (j := 3) (ℓ := 1) (by decide) (by decide) (by decide)
  have hB1 : bGF 3 1 = (1 + gfX) * (2 * gfX ^ 3 * gfY ^ 2 + gfX ^ 2 * gfY * bGF 3 1) := by
    nth_rw 1 [hb1]; rw [hc1, hb2, hc2, hb3]; ring
  calc bGF 3 1 * (1 - gfX ^ 2 * gfY - gfX ^ 3 * gfY)
      = bGF 3 1 - (gfX ^ 2 * gfY + gfX ^ 3 * gfY) * bGF 3 1 := by ring
    _ = (1 + gfX) * (2 * gfX ^ 3 * gfY ^ 2 + gfX ^ 2 * gfY * bGF 3 1) -
          (gfX ^ 2 * gfY + gfX ^ 3 * gfY) * bGF 3 1 := by nth_rw 1 [hB1]
    _ = 2 * gfX ^ 3 * gfY ^ 2 * (1 + gfX) := by ring

/-- Polynomial equation for `I_{\{1,3\}}(x, y)`. -/
theorem indecompMeanderGF_one_three_mul :
    indecompMeanderGF {1, 3} * (1 - gfX ^ 2 * gfY - gfX ^ 3 * gfY) =
      (gfX * gfY + gfX ^ 3 * gfY ^ 3) * (1 - gfX ^ 2 * gfY - gfX ^ 3 * gfY) +
        2 * gfX ^ 3 * gfY ^ 2 * (1 + gfX) := by
  rw [indecompMeanderGF_one_j_eq_add_bGF (by decide : 2 ≤ 3), add_mul, bGF_one_three_mul]

/-- Explicit bivariate generating function for indecomposable `{1, 3}` meanders (`line 788`):
`I_{\{1,3\}}(x, y) = xy + x^3 y^3 + \frac{2 x^3 y^2 (1 + x)}{1 - x^2 y - x^3 y}`. -/
theorem indecompMeanderGF_one_three_eq :
    indecompMeanderGF {1, 3} = gfX * gfY + gfX ^ 3 * gfY ^ 3 +
      2 * gfX ^ 3 * gfY ^ 2 * (1 + gfX) * (1 - gfX ^ 2 * gfY - gfX ^ 3 * gfY)⁻¹ := by
  have hc : MvPowerSeries.constantCoeff
      (1 - gfX ^ 2 * gfY - gfX ^ 3 * gfY : MvPowerSeries (Fin 2) ℚ) ≠ 0 := by simp
  rw [(MvPowerSeries.eq_mul_inv_iff_mul_eq hc).mpr indecompMeanderGF_one_three_mul, add_mul,
    mul_assoc (gfX * gfY + gfX ^ 3 * gfY ^ 3), MvPowerSeries.mul_inv_cancel _ hc, mul_one]

/-- Recurrence `i_{n,k}^{\{1,3\}} = i_{n-2,k-1}^{\{1,3\}} + i_{n-3,k-1}^{\{1,3\}}` for `n ≥ 7`
(`line 786`). -/
theorem indecompCount_one_three_rec {n : ℕ} (hn : 7 ≤ n) (k : ℕ) :
    indecompCount {1, 3} n k =
      indecompCount {1, 3} (n - 2) (k - 1) + indecompCount {1, 3} (n - 3) (k - 1) := by
  have h := congr_arg (MvPowerSeries.coeff (bivDeg n k)) indecompMeanderGF_one_three_mul
  rw [show indecompMeanderGF {1, 3} * (1 - gfX ^ 2 * gfY - gfX ^ 3 * gfY) =
      indecompMeanderGF {1, 3} - gfX ^ 2 * gfY ^ 1 * indecompMeanderGF {1, 3} -
        gfX ^ 3 * gfY ^ 1 * indecompMeanderGF {1, 3} by ring,
    show (gfX * gfY + gfX ^ 3 * gfY ^ 3) * (1 - gfX ^ 2 * gfY - gfX ^ 3 * gfY) +
        2 * gfX ^ 3 * gfY ^ 2 * (1 + gfX) =
      gfX ^ 1 * gfY ^ 1 + gfX ^ 3 * gfY ^ 3 + gfX ^ 3 * gfY ^ 2 - gfX ^ 5 * gfY ^ 4 -
        gfX ^ 6 * gfY ^ 4 + gfX ^ 4 * gfY ^ 2 by ring] at h
  simp only [map_sub, map_add, coeff_indecompMeanderGF, bivDeg_zero_apply, bivDeg_one_apply,
    coeff_bivDeg_monomial_indecomp (by omega : 2 < n),
    coeff_bivDeg_monomial_indecomp (by omega : 3 < n),
    coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 1 < n),
    coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 3 < n),
    coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 4 < n),
    coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 5 < n),
    coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 6 < n)] at h
  exact_mod_cast (by linarith : (indecompCount {1, 3} n k : ℚ) =
    indecompCount {1, 3} (n - 2) (k - 1) + indecompCount {1, 3} (n - 3) (k - 1))

/-- Polynomial equation for Theorem 3.6:
`A_{\{1,3\}}(x, y) ((1 - x^2 y - x^3 y)(1 - x y - x^3 y^3) - 2 x^3 y^2 (1 + x)) =
1 - x^2 y - x^3 y`. -/
theorem meanderGF_one_three_mul :
    meanderGF {1, 3} * ((1 - gfX ^ 2 * gfY - gfX ^ 3 * gfY) *
        (1 - gfX * gfY - gfX ^ 3 * gfY ^ 3) - 2 * gfX ^ 3 * gfY ^ 2 * (1 + gfX)) =
      1 - gfX ^ 2 * gfY - gfX ^ 3 * gfY := by
  have h := meanderGF_mul_eq_of_indecomp indecompMeanderGF_one_three_mul
  convert h using 2; ring

/-- Theorem 3.6 (`\label{thm: 13Indec}`, line 774):
`A_{\{1,3\}}(x, y) = \frac{1 - x^2 y - x^3 y}{(1 - x^2 y - x^3 y)(1 - x y - x^3 y^3) -
2 x^3 y^2 (1 + x)}`. -/
theorem meanderGF_one_three_eq :
    meanderGF {1, 3} = (1 - gfX ^ 2 * gfY - gfX ^ 3 * gfY) *
      ((1 - gfX ^ 2 * gfY - gfX ^ 3 * gfY) * (1 - gfX * gfY - gfX ^ 3 * gfY ^ 3) -
        2 * gfX ^ 3 * gfY ^ 2 * (1 + gfX))⁻¹ := by
  convert meanderGF_eq_mul_inv_of_indecomp indecompMeanderGF_one_three_mul (by simp) using 3; ring

/-- Theorem 3.6 (`\label{thm: 13Indec}`, line 777): for any `c ≥ 1`,
`A_{\{c, 3c\}}(x, y) = A_{\{1, 3\}}(x^c, y^c)`. -/
theorem meanderGF_one_three_scale {c : ℕ} (hc : 1 ≤ c) :
    meanderGF {c, 3 * c} = MvPowerSeries.subst
      (fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c)
      (meanderGF {1, 3}) := pair_one_scale_eq 3 hc

/-- Explicit scaled rational form for `A_{\{c, 3c\}}(x, y)` (`c ≥ 1`). -/
theorem meanderGF_one_three_scale_eq {c : ℕ} (hc : 1 ≤ c) :
    meanderGF {c, 3 * c} = (1 - gfX ^ (2 * c) * gfY ^ c - gfX ^ (3 * c) * gfY ^ c) *
      ((1 - gfX ^ (2 * c) * gfY ^ c - gfX ^ (3 * c) * gfY ^ c) *
        (1 - gfX ^ c * gfY ^ c - gfX ^ (3 * c) * gfY ^ (3 * c)) -
        2 * gfX ^ (3 * c) * gfY ^ (2 * c) * (1 + gfX ^ c))⁻¹ := by
  rw [pair_one_scale_subst_rw 3 hc meanderGF_one_three_mul (by simp)]
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
    MvPowerSeries.substAlgHom_X, ← pow_mul, Nat.mul_comm c 2, Nat.mul_comm c 3]

/-! ### Theorem 3.7: Enumeration for `{1, 4}` and `{c, 4c}` -/

private lemma bGF_one_four_mul :
    bGF 4 1 * (1 - gfX ^ 2 - gfX ^ 4 - gfX ^ 3 * gfY + gfX ^ 6) =
      2 * gfX ^ 4 * gfY * (gfX + gfY - gfX ^ 3) := by
  have hAcyc : IsAcyclicSet ({1, 4} : Set ℕ) :=
    (isAcyclicSet_pair_one_iff (by decide)).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hb4 : bGF 4 4 = 2 * gfX ^ 4 * gfY ^ 2 := by simpa using bGF_self (j := 4) (by decide)
  have hb1 : bGF 4 1 = bGF 4 2 + cGF 4 1 := bGF_eq_succ_add (by decide) (by decide) (by decide)
  have hb2 : bGF 4 2 = bGF 4 3 + cGF 4 2 := bGF_eq_succ_add (by decide) (by decide) (by decide)
  have hb3 : bGF 4 3 = bGF 4 4 + cGF 4 3 := bGF_eq_succ_add (by decide) (by decide) (by decide)
  have hc3 : cGF 4 3 = gfX ^ 3 * gfY * bGF 4 1 := by
    simpa using cGF_ge_half (j := 4) (ℓ := 3) (by decide) (by decide) (by decide)
  have hc2 : cGF 4 2 = gfX ^ 2 * bGF 4 2 := by
    simpa using cGF_ge_half (j := 4) (ℓ := 2) (by decide) (by decide) (by decide)
  have hc1 : cGF 4 1 = 2 * gfX ^ 5 * gfY + gfX ^ 4 * bGF 4 1 := by
    simpa using cGF_lt_half (j := 4) (ℓ := 1) hAcyc (by decide) (by decide)
  have h3 : bGF 4 3 = 2 * gfX ^ 4 * gfY ^ 2 + gfX ^ 3 * gfY * bGF 4 1 := by rw [hb3, hb4, hc3]
  have h2' : bGF 4 2 = bGF 4 3 + gfX ^ 2 * bGF 4 2 := by nth_rw 1 [hb2]; rw [hc2]
  have h2 : bGF 4 2 * (1 - gfX ^ 2) = 2 * gfX ^ 4 * gfY ^ 2 + gfX ^ 3 * gfY * bGF 4 1 := by
    calc bGF 4 2 * (1 - gfX ^ 2) = bGF 4 2 - gfX ^ 2 * bGF 4 2 := by ring
      _ = (bGF 4 3 + gfX ^ 2 * bGF 4 2) - gfX ^ 2 * bGF 4 2 := by nth_rw 1 [h2']
      _ = 2 * gfX ^ 4 * gfY ^ 2 + gfX ^ 3 * gfY * bGF 4 1 := by rw [h3]; ring
  have h1' : bGF 4 1 = bGF 4 2 + 2 * gfX ^ 5 * gfY + gfX ^ 4 * bGF 4 1 := by
    nth_rw 1 [hb1]; rw [hc1]; ring
  have h1 : bGF 4 1 - (2 * gfX ^ 5 * gfY + gfX ^ 4 * bGF 4 1) = bGF 4 2 := by
    nth_rw 1 [h1']; ring
  calc bGF 4 1 * (1 - gfX ^ 2 - gfX ^ 4 - gfX ^ 3 * gfY + gfX ^ 6)
      = (bGF 4 1 - (2 * gfX ^ 5 * gfY + gfX ^ 4 * bGF 4 1)) * (1 - gfX ^ 2) +
          2 * gfX ^ 5 * gfY * (1 - gfX ^ 2) - gfX ^ 3 * gfY * bGF 4 1 := by ring
    _ = (2 * gfX ^ 4 * gfY ^ 2 + gfX ^ 3 * gfY * bGF 4 1) +
          2 * gfX ^ 5 * gfY * (1 - gfX ^ 2) - gfX ^ 3 * gfY * bGF 4 1 := by rw [h1, h2]
    _ = 2 * gfX ^ 4 * gfY * (gfX + gfY - gfX ^ 3) := by ring

/-- Polynomial equation for `I_{\{1,4\}}(x, y)` (`line 828`). -/
theorem indecompMeanderGF_one_four_mul :
    indecompMeanderGF {1, 4} * (1 - gfX ^ 2 - gfX ^ 4 - gfX ^ 3 * gfY + gfX ^ 6) =
      (gfX * gfY + gfX ^ 4 * gfY ^ 4) * (1 - gfX ^ 2 - gfX ^ 4 - gfX ^ 3 * gfY + gfX ^ 6) +
        2 * gfX ^ 4 * gfY * (gfX + gfY - gfX ^ 3) := by
  rw [indecompMeanderGF_one_j_eq_add_bGF (by decide : 2 ≤ 4), add_mul, bGF_one_four_mul]

/-- Explicit bivariate generating function for indecomposable `{1, 4}` meanders (`line 828`):
`I_{\{1,4\}}(x, y) = xy + x^4 y^4 + \frac{2 x^4 y (x + y - x^3)}{1 - x^2 - x^4 - x^3 y + x^6}`.
-/
theorem indecompMeanderGF_one_four_eq :
    indecompMeanderGF {1, 4} = gfX * gfY + gfX ^ 4 * gfY ^ 4 +
      2 * gfX ^ 4 * gfY * (gfX + gfY - gfX ^ 3) *
        (1 - gfX ^ 2 - gfX ^ 4 - gfX ^ 3 * gfY + gfX ^ 6)⁻¹ := by
  have hc : MvPowerSeries.constantCoeff
      (1 - gfX ^ 2 - gfX ^ 4 - gfX ^ 3 * gfY + gfX ^ 6 : MvPowerSeries (Fin 2) ℚ) ≠ 0 := by simp
  rw [(MvPowerSeries.eq_mul_inv_iff_mul_eq hc).mpr indecompMeanderGF_one_four_mul, add_mul,
    mul_assoc (gfX * gfY + gfX ^ 4 * gfY ^ 4), MvPowerSeries.mul_inv_cancel _ hc, mul_one]

/-- Recurrence `i_{n,k}^{\{1,4\}} + i_{n-6,k}^{\{1,4\}} = i_{n-2,k}^{\{1,4\}} +
i_{n-3,k-1}^{\{1,4\}} + i_{n-4,k}^{\{1,4\}}` for `n > 10` (`line 824`). -/
theorem indecompCount_one_four_rec {n : ℕ} (hn : 11 ≤ n) (k : ℕ) :
    indecompCount {1, 4} n k + indecompCount {1, 4} (n - 6) k =
      indecompCount {1, 4} (n - 2) k + indecompCount {1, 4} (n - 3) (k - 1) +
        indecompCount {1, 4} (n - 4) k := by
  have h := congr_arg (MvPowerSeries.coeff (bivDeg n k)) indecompMeanderGF_one_four_mul
  let f : MvPowerSeries (Fin 2) ℚ :=
    1 - gfX ^ 2 * gfY ^ 0 - gfX ^ 4 * gfY ^ 0 - gfX ^ 3 * gfY ^ 1 + gfX ^ 6 * gfY ^ 0
  have hf_zero : ∀ m k', 6 < m → MvPowerSeries.coeff (bivDeg m k') f = 0 := by
    intro m k' hm
    simp only [f, map_add, map_sub, coeff_bivDeg_one_eq_zero (by omega : 0 < m),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 2 < m),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 4 < m),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 3 < m),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 6 < m)]
    norm_num
  have hrhs : MvPowerSeries.coeff (bivDeg n k)
      ((gfX * gfY + gfX ^ 4 * gfY ^ 4) * (1 - gfX ^ 2 - gfX ^ 4 - gfX ^ 3 * gfY + gfX ^ 6) +
        2 * gfX ^ 4 * gfY * (gfX + gfY - gfX ^ 3)) = 0 := by
    rw [show (gfX * gfY + gfX ^ 4 * gfY ^ 4) *
          (1 - gfX ^ 2 - gfX ^ 4 - gfX ^ 3 * gfY + gfX ^ 6) +
        2 * gfX ^ 4 * gfY * (gfX + gfY - gfX ^ 3) =
      gfX ^ 1 * gfY ^ 1 * f + gfX ^ 4 * gfY ^ 4 * f +
        2 * (gfX ^ 5 * gfY ^ 1) + 2 * (gfX ^ 4 * gfY ^ 2) - 2 * (gfX ^ 7 * gfY ^ 1) by
      dsimp [f]; ring]
    simp only [map_add, map_sub, coeff_ofNat_mul 2,
      coeff_bivDeg_mul_eq_zero_of_lt (by omega : 1 + 6 < n) hf_zero,
      coeff_bivDeg_mul_eq_zero_of_lt (by omega : 4 + 6 < n) hf_zero,
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 5 < n),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 4 < n),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 7 < n)]
    norm_num
  rw [hrhs, show indecompMeanderGF {1, 4} *
      (1 - gfX ^ 2 - gfX ^ 4 - gfX ^ 3 * gfY + gfX ^ 6) =
    indecompMeanderGF {1, 4} - gfX ^ 2 * gfY ^ 0 * indecompMeanderGF {1, 4} -
      gfX ^ 4 * gfY ^ 0 * indecompMeanderGF {1, 4} -
      gfX ^ 3 * gfY ^ 1 * indecompMeanderGF {1, 4} +
      gfX ^ 6 * gfY ^ 0 * indecompMeanderGF {1, 4} by ring] at h
  simp only [map_add, map_sub, coeff_indecompMeanderGF, bivDeg_zero_apply, bivDeg_one_apply,
    coeff_bivDeg_monomial_indecomp (by omega : 2 < n),
    coeff_bivDeg_monomial_indecomp (by omega : 4 < n),
    coeff_bivDeg_monomial_indecomp (by omega : 3 < n),
    coeff_bivDeg_monomial_indecomp (by omega : 6 < n), Nat.sub_zero] at h
  exact_mod_cast (by linarith : (indecompCount {1, 4} n k : ℚ) +
    indecompCount {1, 4} (n - 6) k = indecompCount {1, 4} (n - 2) k +
    indecompCount {1, 4} (n - 3) (k - 1) + indecompCount {1, 4} (n - 4) k)

/-- Integer recurrence `i_{n,k}^{\{1,4\}} = i_{n-2,k}^{\{1,4\}} + i_{n-3,k-1}^{\{1,4\}} +
i_{n-4,k}^{\{1,4\}} - i_{n-6,k}^{\{1,4\}}` for `n > 10` (`line 824`). -/
theorem indecompCount_one_four_rec_int {n : ℕ} (hn : 11 ≤ n) (k : ℕ) :
    (indecompCount {1, 4} n k : ℤ) =
      indecompCount {1, 4} (n - 2) k + indecompCount {1, 4} (n - 3) (k - 1) +
        indecompCount {1, 4} (n - 4) k - indecompCount {1, 4} (n - 6) k := by
  have h : (indecompCount {1, 4} n k : ℤ) + indecompCount {1, 4} (n - 6) k =
      indecompCount {1, 4} (n - 2) k + indecompCount {1, 4} (n - 3) (k - 1) +
        indecompCount {1, 4} (n - 4) k := by exact_mod_cast indecompCount_one_four_rec hn k
  linarith

/-- Polynomial equation for Theorem 3.7:
`A_{\{1,4\}}(x, y) ((1 - xy - x^4 y^4)(1 - x^2 - x^4 - x^3 y + x^6) -
2 x^4 y (x + y - x^3)) = 1 - x^2 - x^4 - x^3 y + x^6`. -/
theorem meanderGF_one_four_mul :
    meanderGF {1, 4} * ((1 - gfX * gfY - gfX ^ 4 * gfY ^ 4) *
        (1 - gfX ^ 2 - gfX ^ 4 - gfX ^ 3 * gfY + gfX ^ 6) -
        2 * gfX ^ 4 * gfY * (gfX + gfY - gfX ^ 3)) =
      1 - gfX ^ 2 - gfX ^ 4 - gfX ^ 3 * gfY + gfX ^ 6 := by
  have h := meanderGF_mul_eq_of_indecomp indecompMeanderGF_one_four_mul
  convert h using 2; ring

/-- Theorem 3.7 (`\label{thm: 14Indec}`, line 805):
`A_{\{1,4\}}(x, y) = \frac{1 - x^2 - x^4 - x^3 y + x^6}{(1 - xy - x^4 y^4)(1 - x^2 - x^4 -
x^3 y + x^6) - 2 x^4 y (x + y - x^3)}`. -/
theorem meanderGF_one_four_eq :
    meanderGF {1, 4} = (1 - gfX ^ 2 - gfX ^ 4 - gfX ^ 3 * gfY + gfX ^ 6) *
      ((1 - gfX * gfY - gfX ^ 4 * gfY ^ 4) *
        (1 - gfX ^ 2 - gfX ^ 4 - gfX ^ 3 * gfY + gfX ^ 6) -
        2 * gfX ^ 4 * gfY * (gfX + gfY - gfX ^ 3))⁻¹ := by
  convert meanderGF_eq_mul_inv_of_indecomp indecompMeanderGF_one_four_mul (by simp) using 3; ring

/-- Theorem 3.7 (`\label{thm: 14Indec}`, line 807): for any `c ≥ 1`,
`A_{\{c, 4c\}}(x, y) = A_{\{1, 4\}}(x^c, y^c)`. -/
theorem meanderGF_one_four_scale {c : ℕ} (hc : 1 ≤ c) :
    meanderGF {c, 4 * c} = MvPowerSeries.subst
      (fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c)
      (meanderGF {1, 4}) := pair_one_scale_eq 4 hc

/-- Explicit scaled rational form for `A_{\{c, 4c\}}(x, y)` (`c ≥ 1`). -/
theorem meanderGF_one_four_scale_eq {c : ℕ} (hc : 1 ≤ c) :
    meanderGF {c, 4 * c} =
      (1 - gfX ^ (2 * c) - gfX ^ (4 * c) - gfX ^ (3 * c) * gfY ^ c + gfX ^ (6 * c)) *
      ((1 - gfX ^ c * gfY ^ c - gfX ^ (4 * c) * gfY ^ (4 * c)) *
        (1 - gfX ^ (2 * c) - gfX ^ (4 * c) - gfX ^ (3 * c) * gfY ^ c + gfX ^ (6 * c)) -
        2 * gfX ^ (4 * c) * gfY ^ c * (gfX ^ c + gfY ^ c - gfX ^ (3 * c)))⁻¹ := by
  rw [pair_one_scale_subst_rw 4 hc meanderGF_one_four_mul (by simp)]
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
    MvPowerSeries.substAlgHom_X, ← pow_mul, Nat.mul_comm c 2, Nat.mul_comm c 3,
    Nat.mul_comm c 4, Nat.mul_comm c 6]

/-! ### Theorem 3.8: Enumeration for `{1, 5}` and `{c, 5c}` -/

private lemma bGF_one_five_mul :
    bGF 5 1 * (1 - gfX ^ 3 * gfY - gfX ^ 4 * gfY ^ 2 - 2 * gfX ^ 5 * gfY -
        gfX ^ 6 * gfY ^ 2 + gfX ^ 8 * gfY ^ 2 + gfX ^ 10 * gfY ^ 2) =
      2 * gfX ^ 5 * gfY ^ 2 * (gfX + gfY + gfX ^ 2 * gfY - gfX ^ 4 * gfY - gfX ^ 6 * gfY) := by
  have hAcyc : IsAcyclicSet ({1, 5} : Set ℕ) :=
    (isAcyclicSet_pair_one_iff (by decide)).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hb5 : bGF 5 5 = 2 * gfX ^ 5 * gfY ^ 3 := by simpa using bGF_self (j := 5) (by decide)
  have hb1 : bGF 5 1 = bGF 5 2 + cGF 5 1 := bGF_eq_succ_add (by decide) (by decide) (by decide)
  have hb2 : bGF 5 2 = bGF 5 3 + cGF 5 2 := bGF_eq_succ_add (by decide) (by decide) (by decide)
  have hb3 : bGF 5 3 = bGF 5 4 + cGF 5 3 := bGF_eq_succ_add (by decide) (by decide) (by decide)
  have hb4 : bGF 5 4 = bGF 5 5 + cGF 5 4 := bGF_eq_succ_add (by decide) (by decide) (by decide)
  have hc4 : cGF 5 4 = gfX ^ 4 * gfY ^ 2 * bGF 5 1 := by
    simpa using cGF_ge_half (j := 5) (ℓ := 4) (by decide) (by decide) (by decide)
  have hc3 : cGF 5 3 = gfX ^ 3 * gfY * bGF 5 2 := by
    simpa using cGF_ge_half (j := 5) (ℓ := 3) (by decide) (by decide) (by decide)
  have hc2 : cGF 5 2 = gfX ^ 2 * bGF 5 3 := by
    simpa using cGF_ge_half (j := 5) (ℓ := 2) (by decide) (by decide) (by decide)
  have hc1 : cGF 5 1 = 2 * gfX ^ 6 * gfY ^ 2 + gfX ^ 5 * gfY * bGF 5 1 := by
    simpa using cGF_lt_half (j := 5) (ℓ := 1) hAcyc (by decide) (by decide)
  have h4 : bGF 5 4 = 2 * gfX ^ 5 * gfY ^ 3 + gfX ^ 4 * gfY ^ 2 * bGF 5 1 := by
    rw [hb4, hb5, hc4]
  have h2 : bGF 5 2 = (1 + gfX ^ 2) * bGF 5 3 := by rw [hb2, hc2]; ring
  have h3' : bGF 5 3 = bGF 5 4 + gfX ^ 3 * gfY * ((1 + gfX ^ 2) * bGF 5 3) := by
    nth_rw 1 [hb3]; rw [hc3, h2]
  have h3 : (1 - gfX ^ 3 * gfY - gfX ^ 5 * gfY) * bGF 5 3 =
      2 * gfX ^ 5 * gfY ^ 3 + gfX ^ 4 * gfY ^ 2 * bGF 5 1 := by
    calc (1 - gfX ^ 3 * gfY - gfX ^ 5 * gfY) * bGF 5 3
        = bGF 5 3 - gfX ^ 3 * gfY * ((1 + gfX ^ 2) * bGF 5 3) := by ring
      _ = (bGF 5 4 + gfX ^ 3 * gfY * ((1 + gfX ^ 2) * bGF 5 3)) -
            gfX ^ 3 * gfY * ((1 + gfX ^ 2) * bGF 5 3) := by nth_rw 1 [h3']
      _ = 2 * gfX ^ 5 * gfY ^ 3 + gfX ^ 4 * gfY ^ 2 * bGF 5 1 := by rw [h4]; ring
  have h1' : bGF 5 1 =
      (1 + gfX ^ 2) * bGF 5 3 + 2 * gfX ^ 6 * gfY ^ 2 + gfX ^ 5 * gfY * bGF 5 1 := by
    nth_rw 1 [hb1]; rw [hc1, h2]; ring
  have h1 : (1 - gfX ^ 5 * gfY) * bGF 5 1 - 2 * gfX ^ 6 * gfY ^ 2 = (1 + gfX ^ 2) * bGF 5 3 := by
    calc (1 - gfX ^ 5 * gfY) * bGF 5 1 - 2 * gfX ^ 6 * gfY ^ 2
        = bGF 5 1 - gfX ^ 5 * gfY * bGF 5 1 - 2 * gfX ^ 6 * gfY ^ 2 := by ring
      _ = ((1 + gfX ^ 2) * bGF 5 3 + 2 * gfX ^ 6 * gfY ^ 2 + gfX ^ 5 * gfY * bGF 5 1) -
            gfX ^ 5 * gfY * bGF 5 1 - 2 * gfX ^ 6 * gfY ^ 2 := by nth_rw 1 [h1']
      _ = (1 + gfX ^ 2) * bGF 5 3 := by ring
  calc bGF 5 1 * (1 - gfX ^ 3 * gfY - gfX ^ 4 * gfY ^ 2 - 2 * gfX ^ 5 * gfY -
          gfX ^ 6 * gfY ^ 2 + gfX ^ 8 * gfY ^ 2 + gfX ^ 10 * gfY ^ 2)
      = (1 - gfX ^ 3 * gfY - gfX ^ 5 * gfY) * ((1 - gfX ^ 5 * gfY) * bGF 5 1 -
          2 * gfX ^ 6 * gfY ^ 2) - (1 + gfX ^ 2) * (gfX ^ 4 * gfY ^ 2 * bGF 5 1) +
          2 * gfX ^ 6 * gfY ^ 2 * (1 - gfX ^ 3 * gfY - gfX ^ 5 * gfY) := by ring
    _ = (1 + gfX ^ 2) * ((1 - gfX ^ 3 * gfY - gfX ^ 5 * gfY) * bGF 5 3) -
          (1 + gfX ^ 2) * (gfX ^ 4 * gfY ^ 2 * bGF 5 1) +
          2 * gfX ^ 6 * gfY ^ 2 * (1 - gfX ^ 3 * gfY - gfX ^ 5 * gfY) := by rw [h1]; ring
    _ = 2 * gfX ^ 5 * gfY ^ 2 * (gfX + gfY + gfX ^ 2 * gfY - gfX ^ 4 * gfY - gfX ^ 6 * gfY) := by
        rw [h3]; ring

/-- Polynomial equation for `I_{\{1,5\}}(x, y)` (`line 865`). -/
theorem indecompMeanderGF_one_five_mul :
    indecompMeanderGF {1, 5} * (1 - gfX ^ 3 * gfY - gfX ^ 4 * gfY ^ 2 - 2 * gfX ^ 5 * gfY -
        gfX ^ 6 * gfY ^ 2 + gfX ^ 8 * gfY ^ 2 + gfX ^ 10 * gfY ^ 2) =
      (gfX * gfY + gfX ^ 5 * gfY ^ 5) * (1 - gfX ^ 3 * gfY - gfX ^ 4 * gfY ^ 2 -
        2 * gfX ^ 5 * gfY - gfX ^ 6 * gfY ^ 2 + gfX ^ 8 * gfY ^ 2 + gfX ^ 10 * gfY ^ 2) +
        2 * gfX ^ 5 * gfY ^ 2 * (gfX + gfY + gfX ^ 2 * gfY - gfX ^ 4 * gfY - gfX ^ 6 * gfY) := by
  rw [indecompMeanderGF_one_j_eq_add_bGF (by decide : 2 ≤ 5), add_mul, bGF_one_five_mul]

/-- Explicit bivariate generating function for indecomposable `{1, 5}` meanders (`line 865`):
`I_{\{1,5\}}(x, y) = xy + x^5 y^5 +
\frac{2 x^5 y^2 (x + y + x^2 y - x^4 y - x^6 y)}{1 - x^3 y - x^4 y^2 - 2 x^5 y - x^6 y^2 +
x^8 y^2 + x^{10} y^2}`. -/
theorem indecompMeanderGF_one_five_eq :
    indecompMeanderGF {1, 5} = gfX * gfY + gfX ^ 5 * gfY ^ 5 +
      2 * gfX ^ 5 * gfY ^ 2 * (gfX + gfY + gfX ^ 2 * gfY - gfX ^ 4 * gfY - gfX ^ 6 * gfY) *
        (1 - gfX ^ 3 * gfY - gfX ^ 4 * gfY ^ 2 - 2 * gfX ^ 5 * gfY -
          gfX ^ 6 * gfY ^ 2 + gfX ^ 8 * gfY ^ 2 + gfX ^ 10 * gfY ^ 2)⁻¹ := by
  have hc : MvPowerSeries.constantCoeff
      (1 - gfX ^ 3 * gfY - gfX ^ 4 * gfY ^ 2 - 2 * gfX ^ 5 * gfY -
        gfX ^ 6 * gfY ^ 2 + gfX ^ 8 * gfY ^ 2 + gfX ^ 10 * gfY ^ 2 :
        MvPowerSeries (Fin 2) ℚ) ≠ 0 := by simp
  rw [(MvPowerSeries.eq_mul_inv_iff_mul_eq hc).mpr indecompMeanderGF_one_five_mul, add_mul,
    mul_assoc (gfX * gfY + gfX ^ 5 * gfY ^ 5), MvPowerSeries.mul_inv_cancel _ hc, mul_one]

/-- Recurrence `i_{n,k}^{\{1,5\}} + i_{n-8,k-2}^{\{1,5\}} + i_{n-10,k-2}^{\{1,5\}} =
i_{n-3,k-1}^{\{1,5\}} + i_{n-4,k-2}^{\{1,5\}} + 2 i_{n-5,k-1}^{\{1,5\}} + i_{n-6,k-2}^{\{1,5\}}`
for `n > 15` (`line 861`). -/
theorem indecompCount_one_five_rec {n : ℕ} (hn : 16 ≤ n) (k : ℕ) :
    indecompCount {1, 5} n k + indecompCount {1, 5} (n - 8) (k - 2) +
        indecompCount {1, 5} (n - 10) (k - 2) =
      indecompCount {1, 5} (n - 3) (k - 1) + indecompCount {1, 5} (n - 4) (k - 2) +
        2 * indecompCount {1, 5} (n - 5) (k - 1) + indecompCount {1, 5} (n - 6) (k - 2) := by
  have h := congr_arg (MvPowerSeries.coeff (bivDeg n k)) indecompMeanderGF_one_five_mul
  let f : MvPowerSeries (Fin 2) ℚ :=
    1 - gfX ^ 3 * gfY ^ 1 - gfX ^ 4 * gfY ^ 2 - 2 * (gfX ^ 5 * gfY ^ 1) -
      gfX ^ 6 * gfY ^ 2 + gfX ^ 8 * gfY ^ 2 + gfX ^ 10 * gfY ^ 2
  have hf_zero : ∀ m k', 10 < m → MvPowerSeries.coeff (bivDeg m k') f = 0 := by
    intro m k' hm
    simp only [f, map_add, map_sub, coeff_ofNat_mul 2, coeff_bivDeg_one_eq_zero (by omega : 0 < m),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 3 < m),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 4 < m),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 5 < m),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 6 < m),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 8 < m),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 10 < m)]
    norm_num
  have hrhs : MvPowerSeries.coeff (bivDeg n k)
      ((gfX * gfY + gfX ^ 5 * gfY ^ 5) * (1 - gfX ^ 3 * gfY - gfX ^ 4 * gfY ^ 2 -
        2 * gfX ^ 5 * gfY - gfX ^ 6 * gfY ^ 2 + gfX ^ 8 * gfY ^ 2 + gfX ^ 10 * gfY ^ 2) +
        2 * gfX ^ 5 * gfY ^ 2 * (gfX + gfY + gfX ^ 2 * gfY - gfX ^ 4 * gfY -
          gfX ^ 6 * gfY)) = 0 := by
    rw [show (gfX * gfY + gfX ^ 5 * gfY ^ 5) * (1 - gfX ^ 3 * gfY - gfX ^ 4 * gfY ^ 2 -
          2 * gfX ^ 5 * gfY - gfX ^ 6 * gfY ^ 2 + gfX ^ 8 * gfY ^ 2 + gfX ^ 10 * gfY ^ 2) +
        2 * gfX ^ 5 * gfY ^ 2 * (gfX + gfY + gfX ^ 2 * gfY - gfX ^ 4 * gfY - gfX ^ 6 * gfY) =
      gfX ^ 1 * gfY ^ 1 * f + gfX ^ 5 * gfY ^ 5 * f +
        2 * (gfX ^ 6 * gfY ^ 2) + 2 * (gfX ^ 5 * gfY ^ 3) + 2 * (gfX ^ 7 * gfY ^ 3) -
        2 * (gfX ^ 9 * gfY ^ 3) - 2 * (gfX ^ 11 * gfY ^ 3) by dsimp [f]; ring]
    simp only [map_add, map_sub, coeff_ofNat_mul 2,
      coeff_bivDeg_mul_eq_zero_of_lt (by omega : 1 + 10 < n) hf_zero,
      coeff_bivDeg_mul_eq_zero_of_lt (by omega : 5 + 10 < n) hf_zero,
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 6 < n),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 5 < n),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 7 < n),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 9 < n),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 11 < n)]
    norm_num
  rw [hrhs, show indecompMeanderGF {1, 5} * (1 - gfX ^ 3 * gfY - gfX ^ 4 * gfY ^ 2 -
      2 * gfX ^ 5 * gfY - gfX ^ 6 * gfY ^ 2 + gfX ^ 8 * gfY ^ 2 + gfX ^ 10 * gfY ^ 2) =
    indecompMeanderGF {1, 5} - gfX ^ 3 * gfY ^ 1 * indecompMeanderGF {1, 5} -
      gfX ^ 4 * gfY ^ 2 * indecompMeanderGF {1, 5} -
      2 * (gfX ^ 5 * gfY ^ 1 * indecompMeanderGF {1, 5}) -
      gfX ^ 6 * gfY ^ 2 * indecompMeanderGF {1, 5} +
      gfX ^ 8 * gfY ^ 2 * indecompMeanderGF {1, 5} +
      gfX ^ 10 * gfY ^ 2 * indecompMeanderGF {1, 5} by ring] at h
  simp only [map_add, map_sub, coeff_ofNat_mul 2, coeff_indecompMeanderGF, bivDeg_zero_apply,
    bivDeg_one_apply, coeff_bivDeg_monomial_indecomp (by omega : 3 < n),
    coeff_bivDeg_monomial_indecomp (by omega : 4 < n),
    coeff_bivDeg_monomial_indecomp (by omega : 5 < n),
    coeff_bivDeg_monomial_indecomp (by omega : 6 < n),
    coeff_bivDeg_monomial_indecomp (by omega : 8 < n),
    coeff_bivDeg_monomial_indecomp (by omega : 10 < n)] at h
  exact_mod_cast (by linarith : (indecompCount {1, 5} n k : ℚ) +
    indecompCount {1, 5} (n - 8) (k - 2) + indecompCount {1, 5} (n - 10) (k - 2) =
    indecompCount {1, 5} (n - 3) (k - 1) + indecompCount {1, 5} (n - 4) (k - 2) +
    2 * indecompCount {1, 5} (n - 5) (k - 1) + indecompCount {1, 5} (n - 6) (k - 2))

/-- Integer recurrence `i_{n,k}^{\{1,5\}} = i_{n-3,k-1}^{\{1,5\}} + i_{n-4,k-2}^{\{1,5\}} +
2 i_{n-5,k-1}^{\{1,5\}} + i_{n-6,k-2}^{\{1,5\}} - i_{n-8,k-2}^{\{1,5\}} - i_{n-10,k-2}^{\{1,5\}}`
for `n > 15` (`line 861`). -/
theorem indecompCount_one_five_rec_int {n : ℕ} (hn : 16 ≤ n) (k : ℕ) :
    (indecompCount {1, 5} n k : ℤ) =
      indecompCount {1, 5} (n - 3) (k - 1) + indecompCount {1, 5} (n - 4) (k - 2) +
        2 * indecompCount {1, 5} (n - 5) (k - 1) + indecompCount {1, 5} (n - 6) (k - 2) -
        indecompCount {1, 5} (n - 8) (k - 2) - indecompCount {1, 5} (n - 10) (k - 2) := by
  have h : (indecompCount {1, 5} n k : ℤ) + indecompCount {1, 5} (n - 8) (k - 2) +
      indecompCount {1, 5} (n - 10) (k - 2) =
      indecompCount {1, 5} (n - 3) (k - 1) + indecompCount {1, 5} (n - 4) (k - 2) +
        2 * indecompCount {1, 5} (n - 5) (k - 1) + indecompCount {1, 5} (n - 6) (k - 2) := by
    exact_mod_cast indecompCount_one_five_rec hn k
  linarith

/-- Polynomial equation for Theorem 3.8 (`\label{thm: 15Indec}`, lines 842–847):
`A_{\{1,5\}}(x, y) g(x, y) = f(x, y)`. -/
theorem meanderGF_one_five_mul :
    let f : MvPowerSeries (Fin 2) ℚ :=
      1 - gfX ^ 3 * gfY - gfX ^ 4 * gfY ^ 2 - 2 * gfX ^ 5 * gfY - gfX ^ 6 * gfY ^ 2 +
        gfX ^ 8 * gfY ^ 2 + gfX ^ 10 * gfY ^ 2
    let g : MvPowerSeries (Fin 2) ℚ :=
      (1 - gfX * gfY - gfX ^ 5 * gfY ^ 5) * f -
        2 * gfX ^ 5 * gfY ^ 2 * (gfX + gfY + gfX ^ 2 * gfY - gfX ^ 4 * gfY - gfX ^ 6 * gfY)
    meanderGF {1, 5} * g = f := by
  intro f g
  have h := meanderGF_mul_eq_of_indecomp indecompMeanderGF_one_five_mul
  convert h using 2; dsimp [f, g]; ring

/-- Theorem 3.8 (`\label{thm: 15Indec}`, lines 842–847):
`A_{\{1,5\}}(x, y) = f(x, y) / g(x, y)`. -/
theorem meanderGF_one_five_eq :
    let f : MvPowerSeries (Fin 2) ℚ :=
      1 - gfX ^ 3 * gfY - gfX ^ 4 * gfY ^ 2 - 2 * gfX ^ 5 * gfY - gfX ^ 6 * gfY ^ 2 +
        gfX ^ 8 * gfY ^ 2 + gfX ^ 10 * gfY ^ 2
    let g : MvPowerSeries (Fin 2) ℚ :=
      (1 - gfX * gfY - gfX ^ 5 * gfY ^ 5) * f -
        2 * gfX ^ 5 * gfY ^ 2 * (gfX + gfY + gfX ^ 2 * gfY - gfX ^ 4 * gfY - gfX ^ 6 * gfY)
    meanderGF {1, 5} = f * g⁻¹ := by
  intro f g
  convert meanderGF_eq_mul_inv_of_indecomp indecompMeanderGF_one_five_mul (by simp) using 3
  dsimp [f, g]; ring

/-- Theorem 3.8 (`\label{thm: 15Indec}`, line 848): for any `c ≥ 1`,
`A_{\{c, 5c\}}(x, y) = A_{\{1, 5\}}(x^c, y^c)`. -/
theorem meanderGF_one_five_scale {c : ℕ} (hc : 1 ≤ c) :
    meanderGF {c, 5 * c} = MvPowerSeries.subst
      (fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c)
      (meanderGF {1, 5}) := pair_one_scale_eq 5 hc

/-- Explicit scaled rational form for `A_{\{c, 5c\}}(x, y)` (`c ≥ 1`). -/
theorem meanderGF_one_five_scale_eq {c : ℕ} (hc : 1 ≤ c) :
    let fc : MvPowerSeries (Fin 2) ℚ :=
      1 - gfX ^ (3 * c) * gfY ^ c - gfX ^ (4 * c) * gfY ^ (2 * c) -
        2 * gfX ^ (5 * c) * gfY ^ c - gfX ^ (6 * c) * gfY ^ (2 * c) +
        gfX ^ (8 * c) * gfY ^ (2 * c) + gfX ^ (10 * c) * gfY ^ (2 * c)
    let gc : MvPowerSeries (Fin 2) ℚ :=
      (1 - gfX ^ c * gfY ^ c - gfX ^ (5 * c) * gfY ^ (5 * c)) * fc -
        2 * gfX ^ (5 * c) * gfY ^ (2 * c) *
          (gfX ^ c + gfY ^ c + gfX ^ (2 * c) * gfY ^ c - gfX ^ (4 * c) * gfY ^ c -
            gfX ^ (6 * c) * gfY ^ c)
    meanderGF {c, 5 * c} = fc * gc⁻¹ := by
  intro fc gc
  have hmul := meanderGF_one_five_mul; dsimp only at hmul
  rw [pair_one_scale_subst_rw 5 hc hmul (by simp)]
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
    MvPowerSeries.substAlgHom_X, ← pow_mul, Nat.mul_comm c 2, Nat.mul_comm c 3, Nat.mul_comm c 4,
    Nat.mul_comm c 5, Nat.mul_comm c 6, Nat.mul_comm c 8, Nat.mul_comm c 10]
  rfl

/-! ### Theorem 3.9: Enumeration for `{1, 7}` and `{c, 7c}` -/

private lemma bGF_one_seven_mul :
    bGF 7 1 * (1 - gfX ^ 4 * gfY - gfX ^ 5 * gfY ^ 2 - gfX ^ 6 * gfY ^ 3 -
        3 * gfX ^ 7 * gfY - 2 * gfX ^ 8 * gfY ^ 2 - gfX ^ 9 * gfY ^ 3 - gfX ^ 18 * gfY ^ 3 -
        gfX ^ 21 * gfY ^ 3 + 2 * gfX ^ 11 * gfY ^ 2 + 2 * gfX ^ 12 * gfY ^ 3 +
        3 * gfX ^ 14 * gfY ^ 2 + 2 * gfX ^ 15 * gfY ^ 3) =
      2 * gfX ^ 7 * gfY ^ 4 + 2 * gfX ^ 8 * gfY ^ 2 + 2 * gfX ^ 9 * gfY ^ 3 +
        2 * gfX ^ 10 * gfY ^ 4 - 2 * gfX ^ 12 * gfY ^ 3 - 4 * gfX ^ 13 * gfY ^ 4 -
        4 * gfX ^ 15 * gfY ^ 3 - 4 * gfX ^ 16 * gfY ^ 4 + 2 * gfX ^ 19 * gfY ^ 4 +
        2 * gfX ^ 22 * gfY ^ 4 := by
  have hAcyc : IsAcyclicSet ({1, 7} : Set ℕ) :=
    (isAcyclicSet_pair_one_iff (by decide)).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hb7 : bGF 7 7 = 2 * gfX ^ 7 * gfY ^ 4 := by simpa using bGF_self (j := 7) (by decide)
  have hb1 : bGF 7 1 = bGF 7 2 + cGF 7 1 := bGF_eq_succ_add (by decide) (by decide) (by decide)
  have hb2 : bGF 7 2 = bGF 7 3 + cGF 7 2 := bGF_eq_succ_add (by decide) (by decide) (by decide)
  have hb3 : bGF 7 3 = bGF 7 4 + cGF 7 3 := bGF_eq_succ_add (by decide) (by decide) (by decide)
  have hb4 : bGF 7 4 = bGF 7 5 + cGF 7 4 := bGF_eq_succ_add (by decide) (by decide) (by decide)
  have hb5 : bGF 7 5 = bGF 7 6 + cGF 7 5 := bGF_eq_succ_add (by decide) (by decide) (by decide)
  have hb6 : bGF 7 6 = bGF 7 7 + cGF 7 6 := bGF_eq_succ_add (by decide) (by decide) (by decide)
  have hc6 : cGF 7 6 = gfX ^ 6 * gfY ^ 3 * bGF 7 1 := by
    simpa using cGF_ge_half (j := 7) (ℓ := 6) (by decide) (by decide) (by decide)
  have hc5 : cGF 7 5 = gfX ^ 5 * gfY ^ 2 * bGF 7 2 := by
    simpa using cGF_ge_half (j := 7) (ℓ := 5) (by decide) (by decide) (by decide)
  have hc4 : cGF 7 4 = gfX ^ 4 * gfY * bGF 7 3 := by
    simpa using cGF_ge_half (j := 7) (ℓ := 4) (by decide) (by decide) (by decide)
  have hc3 : cGF 7 3 = gfX ^ 3 * bGF 7 4 := by
    simpa using cGF_ge_half (j := 7) (ℓ := 3) (by decide) (by decide) (by decide)
  have hc2 : cGF 7 2 = 2 * gfX ^ 9 * gfY ^ 3 + gfX ^ 8 * gfY ^ 2 * bGF 7 1 +
      gfX ^ 7 * gfY * bGF 7 2 := by
    have h := cGF_lt_half (j := 7) (ℓ := 2) hAcyc (by decide) (by decide)
    rw [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} from by decide,
      Finset.sum_pair (by decide)] at h
    simpa using h.trans (by ring)
  have hc1 : cGF 7 1 = 2 * gfX ^ 8 * gfY ^ 2 + gfX ^ 7 * gfY * bGF 7 1 := by
    simpa using cGF_lt_half (j := 7) (ℓ := 1) hAcyc (by decide) (by decide)
  have h3 : bGF 7 3 = (1 + gfX ^ 3) * bGF 7 4 := by rw [hb3, hc3]; ring
  have h4' : bGF 7 4 =
      2 * gfX ^ 7 * gfY ^ 4 + gfX ^ 6 * gfY ^ 3 * bGF 7 1 + gfX ^ 5 * gfY ^ 2 * bGF 7 2 +
        gfX ^ 4 * gfY * ((1 + gfX ^ 3) * bGF 7 4) := by
    nth_rw 1 [hb4]; rw [hc4, hb5, hc5, hb6, hc6, hb7, h3]
  have h4 : (1 - gfX ^ 4 * gfY - gfX ^ 7 * gfY) * bGF 7 4 =
      2 * gfX ^ 7 * gfY ^ 4 + gfX ^ 6 * gfY ^ 3 * bGF 7 1 + gfX ^ 5 * gfY ^ 2 * bGF 7 2 := by
    calc (1 - gfX ^ 4 * gfY - gfX ^ 7 * gfY) * bGF 7 4
        = bGF 7 4 - gfX ^ 4 * gfY * ((1 + gfX ^ 3) * bGF 7 4) := by ring
      _ = (2 * gfX ^ 7 * gfY ^ 4 + gfX ^ 6 * gfY ^ 3 * bGF 7 1 + gfX ^ 5 * gfY ^ 2 * bGF 7 2 +
            gfX ^ 4 * gfY * ((1 + gfX ^ 3) * bGF 7 4)) -
            gfX ^ 4 * gfY * ((1 + gfX ^ 3) * bGF 7 4) := by nth_rw 1 [h4']
      _ = 2 * gfX ^ 7 * gfY ^ 4 + gfX ^ 6 * gfY ^ 3 * bGF 7 1 + gfX ^ 5 * gfY ^ 2 * bGF 7 2 := by
        ring
  let D1 : MvPowerSeries (Fin 2) ℚ := 1 - gfX ^ 4 * gfY - gfX ^ 7 * gfY
  let D2 : MvPowerSeries (Fin 2) ℚ := D1 * (1 - gfX ^ 7 * gfY) - gfX ^ 5 * gfY ^ 2 * (1 + gfX ^ 3)
  have h2_eq : bGF 7 2 = (1 + gfX ^ 3) * bGF 7 4 + 2 * gfX ^ 9 * gfY ^ 3 +
      gfX ^ 8 * gfY ^ 2 * bGF 7 1 + gfX ^ 7 * gfY * bGF 7 2 := by
    nth_rw 1 [hb2]; rw [hc2, h3]; ring
  have h2' : (1 - gfX ^ 7 * gfY) * bGF 7 2 - (2 * gfX ^ 9 * gfY ^ 3 +
      gfX ^ 8 * gfY ^ 2 * bGF 7 1) = (1 + gfX ^ 3) * bGF 7 4 := by
    calc (1 - gfX ^ 7 * gfY) * bGF 7 2 - (2 * gfX ^ 9 * gfY ^ 3 + gfX ^ 8 * gfY ^ 2 * bGF 7 1)
        = bGF 7 2 - gfX ^ 7 * gfY * bGF 7 2 -
            (2 * gfX ^ 9 * gfY ^ 3 + gfX ^ 8 * gfY ^ 2 * bGF 7 1) := by ring
      _ = ((1 + gfX ^ 3) * bGF 7 4 + 2 * gfX ^ 9 * gfY ^ 3 + gfX ^ 8 * gfY ^ 2 * bGF 7 1 +
            gfX ^ 7 * gfY * bGF 7 2) - gfX ^ 7 * gfY * bGF 7 2 -
            (2 * gfX ^ 9 * gfY ^ 3 + gfX ^ 8 * gfY ^ 2 * bGF 7 1) := by nth_rw 1 [h2_eq]
      _ = (1 + gfX ^ 3) * bGF 7 4 := by ring
  have h2 : D2 * bGF 7 2 =
      (1 + gfX ^ 3) * (2 * gfX ^ 7 * gfY ^ 4 + gfX ^ 6 * gfY ^ 3 * bGF 7 1) +
        D1 * (2 * gfX ^ 9 * gfY ^ 3 + gfX ^ 8 * gfY ^ 2 * bGF 7 1) := by
    calc D2 * bGF 7 2 = D1 * ((1 - gfX ^ 7 * gfY) * bGF 7 2 -
          (2 * gfX ^ 9 * gfY ^ 3 + gfX ^ 8 * gfY ^ 2 * bGF 7 1)) -
          (1 + gfX ^ 3) * (gfX ^ 5 * gfY ^ 2 * bGF 7 2) +
          D1 * (2 * gfX ^ 9 * gfY ^ 3 + gfX ^ 8 * gfY ^ 2 * bGF 7 1) := by dsimp [D2]; ring
      _ = (1 + gfX ^ 3) * (D1 * bGF 7 4) - (1 + gfX ^ 3) * (gfX ^ 5 * gfY ^ 2 * bGF 7 2) +
          D1 * (2 * gfX ^ 9 * gfY ^ 3 + gfX ^ 8 * gfY ^ 2 * bGF 7 1) := by rw [h2']; ring
      _ = (1 + gfX ^ 3) * (2 * gfX ^ 7 * gfY ^ 4 + gfX ^ 6 * gfY ^ 3 * bGF 7 1) +
          D1 * (2 * gfX ^ 9 * gfY ^ 3 + gfX ^ 8 * gfY ^ 2 * bGF 7 1) := by
        dsimp [D1] at h4 ⊢; rw [h4]; ring
  have h1_eq : bGF 7 1 = bGF 7 2 + 2 * gfX ^ 8 * gfY ^ 2 + gfX ^ 7 * gfY * bGF 7 1 := by
    nth_rw 1 [hb1]; rw [hc1]; ring
  have h1 : (1 - gfX ^ 7 * gfY) * bGF 7 1 - 2 * gfX ^ 8 * gfY ^ 2 = bGF 7 2 := by
    calc (1 - gfX ^ 7 * gfY) * bGF 7 1 - 2 * gfX ^ 8 * gfY ^ 2
        = bGF 7 1 - gfX ^ 7 * gfY * bGF 7 1 - 2 * gfX ^ 8 * gfY ^ 2 := by ring
      _ = (bGF 7 2 + 2 * gfX ^ 8 * gfY ^ 2 + gfX ^ 7 * gfY * bGF 7 1) -
            gfX ^ 7 * gfY * bGF 7 1 - 2 * gfX ^ 8 * gfY ^ 2 := by nth_rw 1 [h1_eq]
      _ = bGF 7 2 := by ring
  have hLHS : bGF 7 1 * (1 - gfX ^ 4 * gfY - gfX ^ 5 * gfY ^ 2 - gfX ^ 6 * gfY ^ 3 -
      3 * gfX ^ 7 * gfY - 2 * gfX ^ 8 * gfY ^ 2 - gfX ^ 9 * gfY ^ 3 - gfX ^ 18 * gfY ^ 3 -
      gfX ^ 21 * gfY ^ 3 + 2 * gfX ^ 11 * gfY ^ 2 + 2 * gfX ^ 12 * gfY ^ 3 +
      3 * gfX ^ 14 * gfY ^ 2 + 2 * gfX ^ 15 * gfY ^ 3) =
      D2 * ((1 - gfX ^ 7 * gfY) * bGF 7 1 - 2 * gfX ^ 8 * gfY ^ 2) -
        ((1 + gfX ^ 3) * (gfX ^ 6 * gfY ^ 3 * bGF 7 1) +
          D1 * (gfX ^ 8 * gfY ^ 2 * bGF 7 1)) + 2 * gfX ^ 8 * gfY ^ 2 * D2 := by
    dsimp [D2, D1]; ring
  rw [hLHS, h1, h2]
  dsimp [D2, D1]; ring

/-- Polynomial equation for `I_{\{1,7\}}(x, y)` (`lines 922–927`). -/
theorem indecompMeanderGF_one_seven_mul :
    let f : MvPowerSeries (Fin 2) ℚ :=
      1 - gfX ^ 4 * gfY - gfX ^ 5 * gfY ^ 2 - gfX ^ 6 * gfY ^ 3 - 3 * gfX ^ 7 * gfY -
        2 * gfX ^ 8 * gfY ^ 2 - gfX ^ 9 * gfY ^ 3 - gfX ^ 18 * gfY ^ 3 - gfX ^ 21 * gfY ^ 3 +
        2 * gfX ^ 11 * gfY ^ 2 + 2 * gfX ^ 12 * gfY ^ 3 + 3 * gfX ^ 14 * gfY ^ 2 +
        2 * gfX ^ 15 * gfY ^ 3
    let numI : MvPowerSeries (Fin 2) ℚ :=
      2 * gfX ^ 7 * gfY ^ 4 + 2 * gfX ^ 8 * gfY ^ 2 + 2 * gfX ^ 9 * gfY ^ 3 +
        2 * gfX ^ 10 * gfY ^ 4 - 2 * gfX ^ 12 * gfY ^ 3 - 4 * gfX ^ 13 * gfY ^ 4 -
        4 * gfX ^ 15 * gfY ^ 3 - 4 * gfX ^ 16 * gfY ^ 4 + 2 * gfX ^ 19 * gfY ^ 4 +
        2 * gfX ^ 22 * gfY ^ 4
    indecompMeanderGF {1, 7} * f = (gfX * gfY + gfX ^ 7 * gfY ^ 7) * f + numI := by
  intro f numI
  rw [indecompMeanderGF_one_j_eq_add_bGF (by decide : 2 ≤ 7), add_mul, bGF_one_seven_mul]

/-- Explicit bivariate generating function for indecomposable `{1, 7}` meanders (`lines 922–927`):
`I_{\{1,7\}}(x, y) = xy + x^7 y^7 + \mathrm{numI} / f`. -/
theorem indecompMeanderGF_one_seven_eq :
    let f : MvPowerSeries (Fin 2) ℚ :=
      1 - gfX ^ 4 * gfY - gfX ^ 5 * gfY ^ 2 - gfX ^ 6 * gfY ^ 3 - 3 * gfX ^ 7 * gfY -
        2 * gfX ^ 8 * gfY ^ 2 - gfX ^ 9 * gfY ^ 3 - gfX ^ 18 * gfY ^ 3 - gfX ^ 21 * gfY ^ 3 +
        2 * gfX ^ 11 * gfY ^ 2 + 2 * gfX ^ 12 * gfY ^ 3 + 3 * gfX ^ 14 * gfY ^ 2 +
        2 * gfX ^ 15 * gfY ^ 3
    let numI : MvPowerSeries (Fin 2) ℚ :=
      2 * gfX ^ 7 * gfY ^ 4 + 2 * gfX ^ 8 * gfY ^ 2 + 2 * gfX ^ 9 * gfY ^ 3 +
        2 * gfX ^ 10 * gfY ^ 4 - 2 * gfX ^ 12 * gfY ^ 3 - 4 * gfX ^ 13 * gfY ^ 4 -
        4 * gfX ^ 15 * gfY ^ 3 - 4 * gfX ^ 16 * gfY ^ 4 + 2 * gfX ^ 19 * gfY ^ 4 +
        2 * gfX ^ 22 * gfY ^ 4
    indecompMeanderGF {1, 7} = gfX * gfY + gfX ^ 7 * gfY ^ 7 + numI * f⁻¹ := by
  intro f numI
  have hmul := indecompMeanderGF_one_seven_mul; dsimp only at hmul
  have hc : MvPowerSeries.constantCoeff f ≠ 0 := by simp [f]
  rw [(MvPowerSeries.eq_mul_inv_iff_mul_eq hc).mpr hmul, add_mul,
    mul_assoc (gfX * gfY + gfX ^ 7 * gfY ^ 7), MvPowerSeries.mul_inv_cancel _ hc, mul_one]

/-- Recurrence for `i_{n,k}^{\{1,7\}}` for `n > 28` (`lines 917–918`). -/
theorem indecompCount_one_seven_rec {n : ℕ} (hn : 29 ≤ n) (k : ℕ) :
    indecompCount {1, 7} n k + 2 * indecompCount {1, 7} (n - 11) (k - 2) +
        2 * indecompCount {1, 7} (n - 12) (k - 3) + 3 * indecompCount {1, 7} (n - 14) (k - 2) +
        2 * indecompCount {1, 7} (n - 15) (k - 3) =
      indecompCount {1, 7} (n - 4) (k - 1) + indecompCount {1, 7} (n - 6) (k - 3) +
        3 * indecompCount {1, 7} (n - 7) (k - 1) + indecompCount {1, 7} (n - 5) (k - 2) +
        2 * indecompCount {1, 7} (n - 8) (k - 2) + indecompCount {1, 7} (n - 9) (k - 3) +
        indecompCount {1, 7} (n - 18) (k - 3) + indecompCount {1, 7} (n - 21) (k - 3) := by
  have hmul := indecompMeanderGF_one_seven_mul; dsimp only at hmul
  have h := congr_arg (MvPowerSeries.coeff (bivDeg n k)) hmul
  let f : MvPowerSeries (Fin 2) ℚ :=
    1 - gfX ^ 4 * gfY ^ 1 - gfX ^ 5 * gfY ^ 2 - gfX ^ 6 * gfY ^ 3 - 3 * (gfX ^ 7 * gfY ^ 1) -
      2 * (gfX ^ 8 * gfY ^ 2) - gfX ^ 9 * gfY ^ 3 - gfX ^ 18 * gfY ^ 3 -
      gfX ^ 21 * gfY ^ 3 + 2 * (gfX ^ 11 * gfY ^ 2) + 2 * (gfX ^ 12 * gfY ^ 3) +
      3 * (gfX ^ 14 * gfY ^ 2) + 2 * (gfX ^ 15 * gfY ^ 3)
  have hf_zero : ∀ m k', 21 < m → MvPowerSeries.coeff (bivDeg m k') f = 0 := by
    intro m k' hm
    simp only [f, map_add, map_sub, coeff_ofNat_mul 2, coeff_ofNat_mul 3,
      coeff_bivDeg_one_eq_zero (by omega : 0 < m),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 4 < m),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 5 < m),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 6 < m),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 7 < m),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 8 < m),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 9 < m),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 18 < m),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 21 < m),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 11 < m),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 12 < m),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 14 < m),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 15 < m)]
    norm_num
  have hrhs : MvPowerSeries.coeff (bivDeg n k)
      ((gfX * gfY + gfX ^ 7 * gfY ^ 7) * (1 - gfX ^ 4 * gfY - gfX ^ 5 * gfY ^ 2 -
        gfX ^ 6 * gfY ^ 3 - 3 * gfX ^ 7 * gfY - 2 * gfX ^ 8 * gfY ^ 2 - gfX ^ 9 * gfY ^ 3 -
        gfX ^ 18 * gfY ^ 3 - gfX ^ 21 * gfY ^ 3 + 2 * gfX ^ 11 * gfY ^ 2 +
        2 * gfX ^ 12 * gfY ^ 3 + 3 * gfX ^ 14 * gfY ^ 2 + 2 * gfX ^ 15 * gfY ^ 3) +
        (2 * gfX ^ 7 * gfY ^ 4 + 2 * gfX ^ 8 * gfY ^ 2 + 2 * gfX ^ 9 * gfY ^ 3 +
          2 * gfX ^ 10 * gfY ^ 4 - 2 * gfX ^ 12 * gfY ^ 3 - 4 * gfX ^ 13 * gfY ^ 4 -
          4 * gfX ^ 15 * gfY ^ 3 - 4 * gfX ^ 16 * gfY ^ 4 + 2 * gfX ^ 19 * gfY ^ 4 +
          2 * gfX ^ 22 * gfY ^ 4)) = 0 := by
    rw [show (gfX * gfY + gfX ^ 7 * gfY ^ 7) * (1 - gfX ^ 4 * gfY - gfX ^ 5 * gfY ^ 2 -
          gfX ^ 6 * gfY ^ 3 - 3 * gfX ^ 7 * gfY - 2 * gfX ^ 8 * gfY ^ 2 - gfX ^ 9 * gfY ^ 3 -
          gfX ^ 18 * gfY ^ 3 - gfX ^ 21 * gfY ^ 3 + 2 * gfX ^ 11 * gfY ^ 2 +
          2 * gfX ^ 12 * gfY ^ 3 + 3 * gfX ^ 14 * gfY ^ 2 + 2 * gfX ^ 15 * gfY ^ 3) +
        (2 * gfX ^ 7 * gfY ^ 4 + 2 * gfX ^ 8 * gfY ^ 2 + 2 * gfX ^ 9 * gfY ^ 3 +
          2 * gfX ^ 10 * gfY ^ 4 - 2 * gfX ^ 12 * gfY ^ 3 - 4 * gfX ^ 13 * gfY ^ 4 -
          4 * gfX ^ 15 * gfY ^ 3 - 4 * gfX ^ 16 * gfY ^ 4 + 2 * gfX ^ 19 * gfY ^ 4 +
          2 * gfX ^ 22 * gfY ^ 4) =
      gfX ^ 1 * gfY ^ 1 * f + gfX ^ 7 * gfY ^ 7 * f +
        2 * (gfX ^ 7 * gfY ^ 4) + 2 * (gfX ^ 8 * gfY ^ 2) + 2 * (gfX ^ 9 * gfY ^ 3) +
        2 * (gfX ^ 10 * gfY ^ 4) - 2 * (gfX ^ 12 * gfY ^ 3) - 4 * (gfX ^ 13 * gfY ^ 4) -
        4 * (gfX ^ 15 * gfY ^ 3) - 4 * (gfX ^ 16 * gfY ^ 4) + 2 * (gfX ^ 19 * gfY ^ 4) +
        2 * (gfX ^ 22 * gfY ^ 4) by dsimp [f]; ring]
    simp only [map_add, map_sub, coeff_ofNat_mul 2, coeff_ofNat_mul 4,
      coeff_bivDeg_mul_eq_zero_of_lt (by omega : 1 + 21 < n) hf_zero,
      coeff_bivDeg_mul_eq_zero_of_lt (by omega : 7 + 21 < n) hf_zero,
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 7 < n),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 8 < n),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 9 < n),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 10 < n),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 12 < n),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 13 < n),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 15 < n),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 16 < n),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 19 < n),
      coeff_bivDeg_gfX_pow_mul_gfY_pow_eq_zero (by omega : 22 < n)]
    norm_num
  rw [hrhs, show indecompMeanderGF {1, 7} * (1 - gfX ^ 4 * gfY - gfX ^ 5 * gfY ^ 2 -
      gfX ^ 6 * gfY ^ 3 - 3 * gfX ^ 7 * gfY - 2 * gfX ^ 8 * gfY ^ 2 - gfX ^ 9 * gfY ^ 3 -
      gfX ^ 18 * gfY ^ 3 - gfX ^ 21 * gfY ^ 3 + 2 * gfX ^ 11 * gfY ^ 2 +
      2 * gfX ^ 12 * gfY ^ 3 + 3 * gfX ^ 14 * gfY ^ 2 + 2 * gfX ^ 15 * gfY ^ 3) =
    indecompMeanderGF {1, 7} - gfX ^ 4 * gfY ^ 1 * indecompMeanderGF {1, 7} -
      gfX ^ 5 * gfY ^ 2 * indecompMeanderGF {1, 7} -
      gfX ^ 6 * gfY ^ 3 * indecompMeanderGF {1, 7} -
      3 * (gfX ^ 7 * gfY ^ 1 * indecompMeanderGF {1, 7}) -
      2 * (gfX ^ 8 * gfY ^ 2 * indecompMeanderGF {1, 7}) -
      gfX ^ 9 * gfY ^ 3 * indecompMeanderGF {1, 7} -
      gfX ^ 18 * gfY ^ 3 * indecompMeanderGF {1, 7} -
      gfX ^ 21 * gfY ^ 3 * indecompMeanderGF {1, 7} +
      2 * (gfX ^ 11 * gfY ^ 2 * indecompMeanderGF {1, 7}) +
      2 * (gfX ^ 12 * gfY ^ 3 * indecompMeanderGF {1, 7}) +
      3 * (gfX ^ 14 * gfY ^ 2 * indecompMeanderGF {1, 7}) +
      2 * (gfX ^ 15 * gfY ^ 3 * indecompMeanderGF {1, 7}) by ring] at h
  simp only [map_add, map_sub, coeff_ofNat_mul 2, coeff_ofNat_mul 3, coeff_indecompMeanderGF,
    bivDeg_zero_apply, bivDeg_one_apply, coeff_bivDeg_monomial_indecomp (by omega : 4 < n),
    coeff_bivDeg_monomial_indecomp (by omega : 5 < n),
    coeff_bivDeg_monomial_indecomp (by omega : 6 < n),
    coeff_bivDeg_monomial_indecomp (by omega : 7 < n),
    coeff_bivDeg_monomial_indecomp (by omega : 8 < n),
    coeff_bivDeg_monomial_indecomp (by omega : 9 < n),
    coeff_bivDeg_monomial_indecomp (by omega : 18 < n),
    coeff_bivDeg_monomial_indecomp (by omega : 21 < n),
    coeff_bivDeg_monomial_indecomp (by omega : 11 < n),
    coeff_bivDeg_monomial_indecomp (by omega : 12 < n),
    coeff_bivDeg_monomial_indecomp (by omega : 14 < n),
    coeff_bivDeg_monomial_indecomp (by omega : 15 < n)] at h
  exact_mod_cast (by linarith : (indecompCount {1, 7} n k : ℚ) +
    2 * indecompCount {1, 7} (n - 11) (k - 2) + 2 * indecompCount {1, 7} (n - 12) (k - 3) +
    3 * indecompCount {1, 7} (n - 14) (k - 2) + 2 * indecompCount {1, 7} (n - 15) (k - 3) =
    indecompCount {1, 7} (n - 4) (k - 1) + indecompCount {1, 7} (n - 6) (k - 3) +
    3 * indecompCount {1, 7} (n - 7) (k - 1) + indecompCount {1, 7} (n - 5) (k - 2) +
    2 * indecompCount {1, 7} (n - 8) (k - 2) + indecompCount {1, 7} (n - 9) (k - 3) +
    indecompCount {1, 7} (n - 18) (k - 3) + indecompCount {1, 7} (n - 21) (k - 3))

/-- Integer recurrence for `i_{n,k}^{\{1,7\}}` for `n > 28` (`lines 917–918`). -/
theorem indecompCount_one_seven_rec_int {n : ℕ} (hn : 29 ≤ n) (k : ℕ) :
    (indecompCount {1, 7} n k : ℤ) =
      indecompCount {1, 7} (n - 4) (k - 1) + indecompCount {1, 7} (n - 6) (k - 3) +
        3 * indecompCount {1, 7} (n - 7) (k - 1) + indecompCount {1, 7} (n - 5) (k - 2) +
        2 * indecompCount {1, 7} (n - 8) (k - 2) + indecompCount {1, 7} (n - 9) (k - 3) +
        indecompCount {1, 7} (n - 18) (k - 3) + indecompCount {1, 7} (n - 21) (k - 3) -
        2 * indecompCount {1, 7} (n - 11) (k - 2) - 2 * indecompCount {1, 7} (n - 12) (k - 3) -
        3 * indecompCount {1, 7} (n - 14) (k - 2) - 2 * indecompCount {1, 7} (n - 15) (k - 3) := by
  have h : (indecompCount {1, 7} n k : ℤ) + 2 * indecompCount {1, 7} (n - 11) (k - 2) +
      2 * indecompCount {1, 7} (n - 12) (k - 3) + 3 * indecompCount {1, 7} (n - 14) (k - 2) +
      2 * indecompCount {1, 7} (n - 15) (k - 3) =
      indecompCount {1, 7} (n - 4) (k - 1) + indecompCount {1, 7} (n - 6) (k - 3) +
        3 * indecompCount {1, 7} (n - 7) (k - 1) + indecompCount {1, 7} (n - 5) (k - 2) +
        2 * indecompCount {1, 7} (n - 8) (k - 2) + indecompCount {1, 7} (n - 9) (k - 3) +
        indecompCount {1, 7} (n - 18) (k - 3) + indecompCount {1, 7} (n - 21) (k - 3) := by
    exact_mod_cast indecompCount_one_seven_rec hn k
  linarith

/-- Polynomial equation for Theorem 3.9 (`\label{thm: 17Indec}`, lines 873–878):
`A_{\{1,7\}}(x, y) g(x, y) = f(x, y)`. -/
theorem meanderGF_one_seven_mul :
    let f : MvPowerSeries (Fin 2) ℚ :=
      1 - gfX ^ 4 * gfY - gfX ^ 5 * gfY ^ 2 - gfX ^ 6 * gfY ^ 3 - 3 * gfX ^ 7 * gfY -
        2 * gfX ^ 8 * gfY ^ 2 - gfX ^ 9 * gfY ^ 3 - gfX ^ 18 * gfY ^ 3 - gfX ^ 21 * gfY ^ 3 +
        2 * gfX ^ 11 * gfY ^ 2 + 2 * gfX ^ 12 * gfY ^ 3 + 3 * gfX ^ 14 * gfY ^ 2 +
        2 * gfX ^ 15 * gfY ^ 3
    let g : MvPowerSeries (Fin 2) ℚ :=
      f * (1 - gfX * gfY - gfX ^ 7 * gfY ^ 7) - 2 * gfX ^ 7 * gfY ^ 4 -
        2 * gfX ^ 8 * gfY ^ 2 - 2 * gfX ^ 9 * gfY ^ 3 - 2 * gfX ^ 10 * gfY ^ 4 +
        2 * gfX ^ 12 * gfY ^ 3 + 4 * gfX ^ 13 * gfY ^ 4 + 4 * gfX ^ 15 * gfY ^ 3 +
        4 * gfX ^ 16 * gfY ^ 4 - 2 * gfX ^ 19 * gfY ^ 4 - 2 * gfX ^ 22 * gfY ^ 4
    meanderGF {1, 7} * g = f := by
  intro f g
  have hmul := indecompMeanderGF_one_seven_mul; dsimp only at hmul
  have h := meanderGF_mul_eq_of_indecomp hmul
  convert h using 2; dsimp [f, g]; ring

/-- Theorem 3.9 (`\label{thm: 17Indec}`, lines 873–878):
`A_{\{1,7\}}(x, y) = f(x, y) / g(x, y)`. -/
theorem meanderGF_one_seven_eq :
    let f : MvPowerSeries (Fin 2) ℚ :=
      1 - gfX ^ 4 * gfY - gfX ^ 5 * gfY ^ 2 - gfX ^ 6 * gfY ^ 3 - 3 * gfX ^ 7 * gfY -
        2 * gfX ^ 8 * gfY ^ 2 - gfX ^ 9 * gfY ^ 3 - gfX ^ 18 * gfY ^ 3 - gfX ^ 21 * gfY ^ 3 +
        2 * gfX ^ 11 * gfY ^ 2 + 2 * gfX ^ 12 * gfY ^ 3 + 3 * gfX ^ 14 * gfY ^ 2 +
        2 * gfX ^ 15 * gfY ^ 3
    let g : MvPowerSeries (Fin 2) ℚ :=
      f * (1 - gfX * gfY - gfX ^ 7 * gfY ^ 7) - 2 * gfX ^ 7 * gfY ^ 4 -
        2 * gfX ^ 8 * gfY ^ 2 - 2 * gfX ^ 9 * gfY ^ 3 - 2 * gfX ^ 10 * gfY ^ 4 +
        2 * gfX ^ 12 * gfY ^ 3 + 4 * gfX ^ 13 * gfY ^ 4 + 4 * gfX ^ 15 * gfY ^ 3 +
        4 * gfX ^ 16 * gfY ^ 4 - 2 * gfX ^ 19 * gfY ^ 4 - 2 * gfX ^ 22 * gfY ^ 4
    meanderGF {1, 7} = f * g⁻¹ := by
  intro f g
  have hmul := indecompMeanderGF_one_seven_mul; dsimp only at hmul
  convert meanderGF_eq_mul_inv_of_indecomp hmul (by simp) using 3
  dsimp [f, g]; ring

/-- Theorem 3.9 (`\label{thm: 17Indec}`, line 879): for any `c ≥ 1`,
`A_{\{c, 7c\}}(x, y) = A_{\{1, 7\}}(x^c, y^c)`. -/
theorem meanderGF_one_seven_scale {c : ℕ} (hc : 1 ≤ c) :
    meanderGF {c, 7 * c} = MvPowerSeries.subst
      (fun s : Fin 2 ↦ (MvPowerSeries.X s : MvPowerSeries (Fin 2) ℚ) ^ c)
      (meanderGF {1, 7}) := pair_one_scale_eq 7 hc

/-- Explicit scaled rational form for `A_{\{c, 7c\}}(x, y)` (`c ≥ 1`). -/
theorem meanderGF_one_seven_scale_eq {c : ℕ} (hc : 1 ≤ c) :
    let fc : MvPowerSeries (Fin 2) ℚ :=
      1 - gfX ^ (4 * c) * gfY ^ c - gfX ^ (5 * c) * gfY ^ (2 * c) -
        gfX ^ (6 * c) * gfY ^ (3 * c) - 3 * gfX ^ (7 * c) * gfY ^ c -
        2 * gfX ^ (8 * c) * gfY ^ (2 * c) - gfX ^ (9 * c) * gfY ^ (3 * c) -
        gfX ^ (18 * c) * gfY ^ (3 * c) - gfX ^ (21 * c) * gfY ^ (3 * c) +
        2 * gfX ^ (11 * c) * gfY ^ (2 * c) + 2 * gfX ^ (12 * c) * gfY ^ (3 * c) +
        3 * gfX ^ (14 * c) * gfY ^ (2 * c) + 2 * gfX ^ (15 * c) * gfY ^ (3 * c)
    let gc : MvPowerSeries (Fin 2) ℚ :=
      fc * (1 - gfX ^ c * gfY ^ c - gfX ^ (7 * c) * gfY ^ (7 * c)) -
        2 * gfX ^ (7 * c) * gfY ^ (4 * c) - 2 * gfX ^ (8 * c) * gfY ^ (2 * c) -
        2 * gfX ^ (9 * c) * gfY ^ (3 * c) - 2 * gfX ^ (10 * c) * gfY ^ (4 * c) +
        2 * gfX ^ (12 * c) * gfY ^ (3 * c) + 4 * gfX ^ (13 * c) * gfY ^ (4 * c) +
        4 * gfX ^ (15 * c) * gfY ^ (3 * c) + 4 * gfX ^ (16 * c) * gfY ^ (4 * c) -
        2 * gfX ^ (19 * c) * gfY ^ (4 * c) - 2 * gfX ^ (22 * c) * gfY ^ (4 * c)
    meanderGF {c, 7 * c} = fc * gc⁻¹ := by
  intro fc gc
  have hmul := meanderGF_one_seven_mul; dsimp only at hmul
  rw [pair_one_scale_subst_rw 7 hc hmul (by simp)]
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
    MvPowerSeries.substAlgHom_X, ← pow_mul, Nat.mul_comm c 2, Nat.mul_comm c 3, Nat.mul_comm c 4,
    Nat.mul_comm c 5, Nat.mul_comm c 6, Nat.mul_comm c 7, Nat.mul_comm c 8, Nat.mul_comm c 9,
    Nat.mul_comm c 10, Nat.mul_comm c 11, Nat.mul_comm c 12, Nat.mul_comm c 13, Nat.mul_comm c 14,
    Nat.mul_comm c 15, Nat.mul_comm c 16, Nat.mul_comm c 18, Nat.mul_comm c 19, Nat.mul_comm c 21,
    Nat.mul_comm c 22]
  rfl

end Papers.arxiv_2512_05890
end
