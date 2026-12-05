module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moussa Ahmia, José L. Ramírez, Diego
   Villamizar, "Inversions in Colored Permutations, Derangements, and Involutions",
   arXiv:2505.01550, https://arxiv.org/abs/2505.01550, DOI:
   https://doi.org/10.1016/j.aam.2025.102999. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01550.ClassicalLehmer

/-!
# Colored Lehmer Code Bijection, Composition Decomposition, and Equidistribution

This module formalizes the main theorems and examples of Section 2 of Ahmia, Ramírez, and
Villamizar (`arXiv:2505.01550`): the weight-preserving bijection
`coloredPermEquivColoredLehmerCode` between `ColoredPerm c n` and `ColoredLehmerCode c n`,
the bounded-composition division-algorithm decomposition `coloredLehmerDecompEquiv`, the
enumeration theorem `card_coloredLehmerCodeOfSum` ($|\mathcal{L}_{n,k}^{(c)}| = i_c(n, k)$),
equidistribution with the alternative statistic `altColoredInv`, and the Section 2 examples.

## Main declarations

* `Papers.arxiv_2505_01550.ColoredPerm.coloredStepWeight`, `coloredStepEquiv`,
  `coloredPermEquivColoredLehmerCode`, `sum_coloredPermEquivColoredLehmerCode`,
  `coloredPermEquivColoredLehmerCode_one_apply`: recursive weight-preserving bijection
  $G_{c,n} \simeq \mathcal{L}_n^{(c)}$.
* `Papers.arxiv_2505_01550.ColoredPerm.boundedCompositions`, `coloredLehmerDecompEquiv`,
  `card_coloredLehmerCodeOfSum_eq_sum`, `coloredMahonian_eq_sum_boundedCompositions`,
  `card_coloredLehmerCodeOfSum`, `card_filter_coloredLehmerCodeFinset_two`: composition
  decomposition and Theorem `\ref{thmcollehcode}`.
* `Papers.arxiv_2505_01550.ColoredPerm.altColoredInv`, `sum_pow_altColoredInv_eq`,
  `card_filter_altColoredInv_eq`, `altColoredPermEquivColoredLehmerCode`: alternative statistic
  $\widetilde{\mathrm{inv}}_c$ and equidistribution.
* `Papers.arxiv_2505_01550.ColoredPerm.coloredLehmerCodeOfSum_two_four_five_card`,
  `coloredMahonian_two_three_table`, `altColoredInv_two_three_table`: Section 2 concrete checks.

## Source correspondence

Section 2 of `main.tex` (`arXiv:2505.01550`), lines 239–298:
* Lines 239–266 (`\label{thmcollehcode}`, `\mathbf{Com}_{n,b}^{<c}`, division decomposition):
  `boundedCompositions`, `sum_card_boundedCompositions_mul_pow`, `prod_qInt_mul_eq_pow_mul_prod`,
  `coloredLehmerDecompEquiv`, `card_coloredLehmerCodeOfSum_eq_sum`,
  `coloredMahonian_eq_sum_boundedCompositions`, `card_coloredLehmerCodeOfSum`.
* Lines 271–298 (`\widetilde{\mathrm{inv}}_c`, `c = 2, n = 3` table, balls-in-boxes remark,
  `\mathcal{L}_{4,5}^{(2)}`): `altColoredInv`, `sum_pow_altColoredInv_eq`,
  `card_filter_altColoredInv_eq`, `altColoredPermEquivColoredLehmerCode`,
  `coloredLehmerCodeOfSum_two_four_five_card`, `witness_0005_mem`, `witness_1310_mem`,
  `witness_0004_notMem`, `coloredMahonian_two_three_table`, `altColoredInv_two_three_table`,
  `card_filter_coloredLehmerCodeFinset_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01550

namespace ColoredPerm

section ColoredLehmerCodes

private theorem card_filter_coloredLehmerCodeFinset_eq (c n k : ℕ) :
    ((coloredLehmerCodeFinset c n).filter fun ℓ ↦ ∑ i : Fin n, ℓ i = k).card =
      (coloredLehmerCodeOfSum c n k).card := by
  refine Finset.card_bij (fun ℓ hℓ ↦ ⟨ℓ, (mem_coloredLehmerCodeFinset_iff c n ℓ).mp
      (Finset.mem_filter.mp hℓ).1⟩) ?_ ?_ ?_
  · intro _ hℓ; exact (mem_coloredLehmerCodeOfSum_iff c n k _).mpr (Finset.mem_filter.mp hℓ).2
  · intro _ _ _ _ heq; exact congrArg Subtype.val heq
  · intro ℓ hℓ
    exact ⟨ℓ.1, Finset.mem_filter.mpr ⟨(mem_coloredLehmerCodeFinset_iff c n ℓ.1).mpr ℓ.2,
      (mem_coloredLehmerCodeOfSum_iff c n k ℓ).mp hℓ⟩, Subtype.ext rfl⟩

/-- Local inversion weight added when inserting `Fin.last n` with color `r` at position `p`. -/
def coloredStepWeight (c n : ℕ) (p : Fin (n + 1)) (r : Fin c) : ℕ :=
  (n - p.val) + if r.val = 0 then 0 else c * p.val + r.val

theorem coloredStepWeight_def (c n : ℕ) (p : Fin (n + 1)) (r : Fin c) :
    coloredStepWeight c n p r = (n - p.val) + if r.val = 0 then 0 else c * p.val + r.val := by
  rfl

private lemma mul_eq_pred_mul_add {c : ℕ} (hc : 1 ≤ c) (x : ℕ) : c * x = (c - 1) * x + x := by
  rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left x hc)]

/-- Upper bound `coloredStepWeight c n p r < c * (n + 1)` for `1 ≤ c`. -/
theorem coloredStepWeight_lt {c n : ℕ} (hc : 1 ≤ c) (p : Fin (n + 1)) (r : Fin c) :
    coloredStepWeight c n p r < c * (n + 1) := by
  rw [coloredStepWeight_def]; have hp : p.val ≤ n := Nat.le_of_lt_succ p.isLt
  split_ifs with hr
  · have hmul : n + 1 ≤ c * (n + 1) := Nat.le_mul_of_pos_left (n + 1) hc; omega
  · have hr' : r.val ≤ c - 1 := Nat.le_pred_of_lt r.isLt
    have hmul : (c - 1) * p.val ≤ (c - 1) * n := Nat.mul_le_mul_left (c - 1) hp
    have hce := mul_eq_pred_mul_add hc p.val
    have hcn : c * (n + 1) = (c - 1) * n + n + c := by
      rw [mul_add, mul_one, mul_eq_pred_mul_add hc n]
    omega

/-- Bijection `(Fin (n + 1) × Fin c) ≃ Fin (c * (n + 1))` for `1 ≤ c`. -/
def coloredStepEquiv (c n : ℕ) (hc : 1 ≤ c) :
    Fin (n + 1) × Fin c ≃ Fin (c * (n + 1)) where
  toFun x := ⟨coloredStepWeight c n x.1 x.2, coloredStepWeight_lt hc x.1 x.2⟩
  invFun w :=
    (if hw : w.val < n + 1 then (⟨n - w.val, by omega⟩, ⟨0, hc⟩)
    else
      have hc2 : 2 ≤ c := by
        by_contra hlt; have hc1 : c = 1 := by omega
        exact hw (by simpa [hc1] using w.isLt)
      have hwsub : w.val - (n + 1) < (c - 1) * (n + 1) := by
        have hadd : c * (n + 1) = (c - 1) * (n + 1) + (n + 1) := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hc)]
        have hw' := w.isLt; omega
      (⟨(w.val - (n + 1)) / (c - 1), Nat.div_lt_of_lt_mul hwsub⟩,
       ⟨(w.val - (n + 1)) % (c - 1) + 1, by
         have hmod := Nat.mod_lt (w.val - (n + 1)) (by omega : 0 < c - 1); omega⟩))
  left_inv x := by
    rcases x with ⟨p, r⟩; dsimp only; by_cases hr : r.val = 0
    · have hsw : coloredStepWeight c n p r = n - p.val := by simp [coloredStepWeight_def, hr]
      have hwlt : coloredStepWeight c n p r < n + 1 := by omega
      simp only [hwlt, ↓reduceDIte]; have hp := p.isLt
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext hr.symm)
    · have hr1 : 1 ≤ r.val := Nat.pos_of_ne_zero hr
      have hc2 : 2 ≤ c := Nat.succ_le_of_lt (lt_of_le_of_lt hr1 r.isLt)
      have hce := mul_eq_pred_mul_add hc p.val; have hp := p.isLt
      have hsw : coloredStepWeight c n p r = (n + 1) + ((c - 1) * p.val + (r.val - 1)) := by
        rw [coloredStepWeight_def, ite_eq_right hr]; omega
      have hwnot : ¬ coloredStepWeight c n p r < n + 1 := by omega
      simp only [hwnot, ↓reduceDIte]
      have hsub : coloredStepWeight c n p r - (n + 1) = (c - 1) * p.val + (r.val - 1) := by omega
      have hrm : r.val - 1 < c - 1 := by have := r.isLt; omega
      have hcm1 : 0 < c - 1 := by omega
      exact Prod.ext (Fin.ext (by
        dsimp only; rw [hsub, Nat.mul_add_div hcm1, Nat.div_eq_of_lt hrm, add_zero]))
        (Fin.ext (by dsimp only; rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hrm]; omega))
  right_inv w := by
    dsimp only; by_cases hw : w.val < n + 1
    · simp only [hw, ↓reduceDIte, coloredStepWeight_def, ↓reduceIte, add_zero]
      exact Fin.ext (by dsimp only; omega)
    · simp only [hw, ↓reduceDIte]
      have hc2 : 2 ≤ c := by
        by_contra hlt; have hc1 : c = 1 := by omega
        exact hw (by simpa [hc1] using w.isLt)
      have hadd : c * (n + 1) = (c - 1) * (n + 1) + (n + 1) := mul_eq_pred_mul_add hc (n + 1)
      have hwsub : w.val - (n + 1) < (c - 1) * (n + 1) := by have hw' := w.isLt; omega
      let q := (w.val - (n + 1)) / (c - 1); let rem := (w.val - (n + 1)) % (c - 1)
      have hdiv : (c - 1) * q + rem = w.val - (n + 1) := Nat.div_add_mod _ _
      have hq : q ≤ n := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hwsub)
      have hce := mul_eq_pred_mul_add hc q
      refine Fin.ext ?_; change coloredStepWeight c n ⟨q, _⟩ ⟨rem + 1, _⟩ = w.val
      rw [coloredStepWeight_def, ite_eq_right (Nat.succ_ne_zero rem)]; dsimp only; omega

@[simp, grind =] theorem coloredStepEquiv_apply_val (c n : ℕ) (hc : 1 ≤ c)
    (p : Fin (n + 1)) (r : Fin c) :
    (coloredStepEquiv c n hc (p, r)).val = coloredStepWeight c n p r := by rfl

/-- Canonical bijection `ColoredPerm c n ≃ ColoredLehmerCode c n` constructed recursively via
`extractMaxEquiv` and `coloredStepEquiv` for `1 ≤ c` (and via empty/unique types at `c = 0`). -/
def coloredPermEquivColoredLehmerCode : ∀ (c n : ℕ), ColoredPerm c n ≃ ColoredLehmerCode c n
  | 0, 0 =>
    { toFun := fun _ ↦ ⟨finZeroElim, fun i ↦ i.elim0⟩, invFun := fun _ ↦ ⟨1, finZeroElim⟩
      left_inv := fun _ ↦ ColoredPerm.ext (Subsingleton.elim _ _) (funext fun i ↦ i.elim0)
      right_inv := fun _ ↦ Subtype.ext (funext fun i ↦ i.elim0) }
  | 0, _ + 1 =>
    { toFun := fun σ ↦ Fin.elim0 (σ.col 0)
      invFun := fun ℓ ↦ False.elim (by have h0 := ℓ.2 0; simp at h0)
      left_inv := fun σ ↦ Fin.elim0 (σ.col 0)
      right_inv := fun ℓ ↦ False.elim (by have h0 := ℓ.2 0; simp at h0) }
  | c + 1, 0 =>
    { toFun := fun _ ↦ ⟨finZeroElim, fun i ↦ i.elim0⟩, invFun := fun _ ↦ ⟨1, finZeroElim⟩
      left_inv := fun _ ↦ ColoredPerm.ext (Subsingleton.elim _ _) (funext fun i ↦ i.elim0)
      right_inv := fun _ ↦ Subtype.ext (funext fun i ↦ i.elim0) }
  | c + 1, n + 1 =>
    (extractMaxEquiv (c + 1) n).trans <|
      (Equiv.prodAssoc (Fin (n + 1)) (Fin (c + 1)) (ColoredPerm (c + 1) n)).symm.trans <|
        (Equiv.prodCongr (coloredStepEquiv (c + 1) n (Nat.succ_pos c))
          (coloredPermEquivColoredLehmerCode (c + 1) n)).trans
          (coloredLehmerCodeSuccEquiv (c + 1) n).symm

private lemma coloredPermEquivColoredLehmerCode_succ_val (c n : ℕ)
    (σ : ColoredPerm (c + 1) (n + 1)) :
    (coloredPermEquivColoredLehmerCode (c + 1) (n + 1) σ).1 =
      Fin.snoc (coloredPermEquivColoredLehmerCode (c + 1) n σ.extractMax).1
        (coloredStepWeight (c + 1) n σ.maxPos σ.maxCol) := by
  rw [coloredPermEquivColoredLehmerCode]
  simp only [Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Prod.map_apply,
    extractMaxEquiv_apply, coloredLehmerCodeSuccEquiv_symm_apply_val, coloredStepEquiv_apply_val]

private lemma sum_coloredPermEquivColoredLehmerCode_succ (c : ℕ) :
    ∀ (n : ℕ) (σ : ColoredPerm (c + 1) n),
      ∑ i : Fin n, (coloredPermEquivColoredLehmerCode (c + 1) n σ).1 i = σ.coloredInv
  | 0, σ => by simp [coloredInv_zero]
  | n + 1, σ => by
    rw [coloredPermEquivColoredLehmerCode_succ_val, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [sum_coloredPermEquivColoredLehmerCode_succ c n σ.extractMax]
    have hinv : insertMax σ.maxPos σ.maxCol σ.extractMax = σ := by
      have h := (extractMaxEquiv (c + 1) n).symm_apply_apply σ
      rwa [extractMaxEquiv_apply, extractMaxEquiv_symm_apply] at h
    have hci := coloredInv_insertMax σ.maxPos σ.maxCol σ.extractMax
    rw [hinv] at hci; rw [hci, coloredStepWeight_def]; split_ifs <;> omega

/-- Weight preservation: the sum of the colored Lehmer code entries of
`coloredPermEquivColoredLehmerCode c n σ` equals `σ.coloredInv`. -/
theorem sum_coloredPermEquivColoredLehmerCode (c n : ℕ) (σ : ColoredPerm c n) :
    ∑ i : Fin n, (coloredPermEquivColoredLehmerCode c n σ).1 i = σ.coloredInv := by
  rcases c with _ | c
  · rcases n with _ | n
    · simp [coloredInv_zero]
    · exact Fin.elim0 (σ.col 0)
  · exact sum_coloredPermEquivColoredLehmerCode_succ c n σ

/-- The inverse of `coloredPermEquivColoredLehmerCode c n` maps a colored Lehmer code to a colored
permutation whose `coloredInv` equals the entry sum. -/
theorem coloredInv_coloredPermEquivColoredLehmerCode_symm (c n : ℕ) (ℓ : ColoredLehmerCode c n) :
    ((coloredPermEquivColoredLehmerCode c n).symm ℓ).coloredInv = ∑ i : Fin n, ℓ.1 i := by
  have h :=
    sum_coloredPermEquivColoredLehmerCode c n ((coloredPermEquivColoredLehmerCode c n).symm ℓ)
  rw [(coloredPermEquivColoredLehmerCode c n).apply_symm_apply ℓ] at h; exact h.symm

private lemma maxPos_eq_permInsertMaxEquiv_fst {c n : ℕ} (σ : ColoredPerm c (n + 1)) :
    σ.maxPos = (permInsertMaxEquiv n σ.perm).1 := by
  rw [maxPos_def, permInsertMaxEquiv_apply_fst]

private lemma extractMax_perm_eq_permInsertMaxEquiv_snd {c n : ℕ} (σ : ColoredPerm c (n + 1)) :
    σ.extractMax.perm = (permInsertMaxEquiv n σ.perm).2 := by rw [extractMax_perm]

/-- Specialization at `c = 1`: `coloredPermEquivColoredLehmerCode 1 n` agrees with
`permEquivLehmerCode n` along `permMulEquiv n`. -/
theorem coloredPermEquivColoredLehmerCode_one_apply :
    ∀ (n : ℕ) (σ : ColoredPerm 1 n),
      (coloredPermEquivColoredLehmerCode 1 n σ).1 =
        (permEquivLehmerCode n (permMulEquiv n σ)).1
  | 0, _ => funext fun i ↦ i.elim0
  | n + 1, σ => by
    have hstep : coloredStepWeight 1 n σ.maxPos σ.maxCol = n - σ.maxPos.val := by
      simp [coloredStepWeight_def]
    have hperm : permInsertMax σ.maxPos σ.extractMax.perm = σ.perm := by
      rw [maxPos_eq_permInsertMaxEquiv_fst, extractMax_perm_eq_permInsertMaxEquiv_snd,
        ← permInsertMaxEquiv_symm_apply]
      exact (permInsertMaxEquiv n).symm_apply_apply σ.perm
    rw [coloredPermEquivColoredLehmerCode_succ_val, hstep,
      coloredPermEquivColoredLehmerCode_one_apply n σ.extractMax, permMulEquiv_apply,
      permMulEquiv_apply, permEquivLehmerCode_apply_val,
      permEquivLehmerCode_apply_val, ← hperm, valueInv_permInsertMax]

/-- Specialization at `c = 1` evaluated on `(permMulEquiv n).symm π`. -/
theorem coloredPermEquivColoredLehmerCode_one_symm_permMulEquiv (n : ℕ)
    (π : Equiv.Perm (Fin n)) :
    (coloredPermEquivColoredLehmerCode 1 n ((permMulEquiv n).symm π)).1 =
      (permEquivLehmerCode n π).1 := by
  rw [coloredPermEquivColoredLehmerCode_one_apply, (permMulEquiv n).apply_symm_apply]

end ColoredLehmerCodes

section BoundedCompositionsAndTheorem

/-- Bounded integer compositions $\mathbf{Com}_{n,b}^{<c}$: `n`-tuples `< c` summing to `b`. -/
def boundedCompositions (c n b : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range c).filter fun x ↦ ∑ i : Fin n, x i = b

theorem boundedCompositions_def (c n b : ℕ) :
    boundedCompositions c n b =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.range c).filter fun x ↦ ∑ i : Fin n, x i = b := by
  rfl

@[simp, grind =] theorem mem_boundedCompositions_iff (c n b : ℕ) (x : Fin n → ℕ) :
    x ∈ boundedCompositions c n b ↔ (∀ i : Fin n, x i < c) ∧ ∑ i : Fin n, x i = b := by
  simp [boundedCompositions_def]

/-- Vanishing of `boundedCompositions c n b` when `n * (c - 1) < b`. -/
theorem boundedCompositions_eq_empty_of_lt {c n b : ℕ} (hb : n * (c - 1) < b) :
    boundedCompositions c n b = ∅ := by
  ext x; simp only [mem_boundedCompositions_iff, Finset.notMem_empty, iff_false]; rintro ⟨hlt, _⟩
  have hle : ∑ i : Fin n, x i ≤ ∑ _i : Fin n, (c - 1) :=
    Finset.sum_le_sum fun i _ ↦ Nat.le_pred_of_lt (hlt i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle; omega

/-- Generating function for $\mathbf{Com}_{n,b}^{<c}$:
$\sum_{b=0}^{n(c-1)} |\mathbf{Com}_{n,b}^{<c}| q^b = [c]_q^n$ for $1 \le c$. -/
theorem sum_card_boundedCompositions_mul_pow {R : Type*} [CommSemiring R] (q : R) (c n : ℕ)
    (hc : 1 ≤ c) :
    (∑ b ∈ Finset.range (n * (c - 1) + 1), ((boundedCompositions c n b).card : R) * q ^ b) =
      (QAnalogue.qInt q c) ^ n := by
  obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' hc
  rw [Nat.add_sub_cancel, QAnalogue.qInt_def, Finset.sum_pow']; simp_rw [Finset.prod_pow_eq_pow_sum]
  have hmaps : ∀ x ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range (c' + 1)),
      (∑ i : Fin n, x i) ∈ Finset.range (n * c' + 1) := fun x hx ↦ by
    have hle : ∑ i : Fin n, x i ≤ ∑ _i : Fin n, c' := Finset.sum_le_sum fun i _ ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hx) i))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← boundedCompositions_def, Finset.sum_congr rfl (g := fun _ ↦ q ^ b) (fun x hx ↦ by
      rw [(mem_boundedCompositions_iff (c' + 1) n b x).mp hx |>.2]), Finset.sum_const, nsmul_eq_mul]

/-- Factorization $\prod_{i=1}^n [i \cdot c]_q = [c]_q^n \prod_{i=1}^n [i]_{q^c}$. -/
theorem prod_qInt_mul_eq_pow_mul_prod {R : Type*} [CommSemiring R] (q : R) (c n : ℕ) :
    (∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt q (i * c)) =
      (QAnalogue.qInt q c) ^ n * ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt (q ^ c) i := by
  have hterm : ∀ i : ℕ, QAnalogue.qInt q (i * c) = QAnalogue.qInt q c * QAnalogue.qInt (q ^ c) i :=
    fun i ↦ by rw [mul_comm, QAnalogue.qInt_mul]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]

/-- Division-algorithm bijection between colored Lehmer codes of sum `k` and pairs `(a, b)` of a
classical Lehmer code `a` and a `< c`-bounded tuple `b` with `c * ∑ a + ∑ b = k` (`1 ≤ c`). -/
def coloredLehmerDecompEquiv (c n k : ℕ) (hc : 1 ≤ c) :
    {ℓ : ColoredLehmerCode c n // ∑ i : Fin n, ℓ.1 i = k} ≃
      {p : LehmerCode n × (Fin n → ℕ) //
        (∀ i : Fin n, p.2 i < c) ∧ c * (∑ i : Fin n, p.1.1 i) + ∑ i : Fin n, p.2 i = k} where
  toFun ℓ :=
    ⟨(⟨fun i ↦ ℓ.1.1 i / c, fun i ↦ Nat.div_lt_of_lt_mul (ℓ.1.2 i)⟩, fun i ↦ ℓ.1.1 i % c),
      ⟨fun i ↦ Nat.mod_lt _ hc, by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; simp_rw [Nat.div_add_mod]; exact ℓ.2⟩⟩
  invFun p :=
    ⟨⟨fun i ↦ c * p.1.1.1 i + p.1.2 i, fun i ↦ by
      have ha : p.1.1.1 i + 1 ≤ i.val + 1 := p.1.1.2 i
      calc c * p.1.1.1 i + p.1.2 i < c * p.1.1.1 i + c := Nat.add_lt_add_left (p.2.1 i) _
        _ = c * (p.1.1.1 i + 1) := by ring
        _ ≤ c * (i.val + 1) := Nat.mul_le_mul_left c ha⟩,
      by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; exact p.2.2⟩
  left_inv _ := Subtype.ext (Subtype.ext (funext fun _ ↦ Nat.div_add_mod _ _))
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, hb, hsum⟩; apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; funext i; dsimp only
      rw [Nat.mul_add_div hc, Nat.div_eq_of_lt (hb i), add_zero]
    · funext i; dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hb i)]

@[simp, grind =] theorem coloredLehmerDecompEquiv_apply_fst_val (c n k : ℕ) (hc : 1 ≤ c)
    (ℓ : {ℓ : ColoredLehmerCode c n // ∑ i : Fin n, ℓ.1 i = k}) (i : Fin n) :
    ((coloredLehmerDecompEquiv c n k hc ℓ).1.1).1 i = ℓ.1.1 i / c := by rfl

@[simp, grind =] theorem coloredLehmerDecompEquiv_apply_snd (c n k : ℕ) (hc : 1 ≤ c)
    (ℓ : {ℓ : ColoredLehmerCode c n // ∑ i : Fin n, ℓ.1 i = k}) (i : Fin n) :
    (coloredLehmerDecompEquiv c n k hc ℓ).1.2 i = ℓ.1.1 i % c := by rfl

@[simp, grind =] theorem coloredLehmerDecompEquiv_symm_apply_val (c n k : ℕ) (hc : 1 ≤ c)
    (p : {p : LehmerCode n × (Fin n → ℕ) //
      (∀ i : Fin n, p.2 i < c) ∧ c * (∑ i : Fin n, p.1.1 i) + ∑ i : Fin n, p.2 i = k})
    (i : Fin n) :
    ((coloredLehmerDecompEquiv c n k hc).symm p).1.1 i = c * p.1.1.1 i + p.1.2 i := by rfl

/-- Intermediate composition identity for $|\mathcal{L}_{n,k}^{(c)}|$ (`1 ≤ c`). -/
theorem card_coloredLehmerCodeOfSum_eq_sum (c n k : ℕ) (hc : 1 ≤ c) :
    (coloredLehmerCodeOfSum c n k).card =
      ∑ b ∈ (Finset.range (k + 1)).filter (fun b ↦ c ∣ k - b),
        (boundedCompositions c n b).card * (lehmerCodeOfSum n ((k - b) / c)).card := by
  let S : Finset (LehmerCode n × (Fin n → ℕ)) :=
    ((Finset.univ : Finset (LehmerCode n)) ×ˢ
        (Fintype.piFinset fun _ : Fin n ↦ Finset.range c)).filter
      fun p ↦ c * (∑ i : Fin n, p.1.1 i) + ∑ i : Fin n, p.2 i = k
  have hcard_eq : (coloredLehmerCodeOfSum c n k).card = S.card := by
    refine Finset.card_bij (fun ℓ hℓ ↦ (coloredLehmerDecompEquiv c n k hc
      ⟨ℓ, (mem_coloredLehmerCodeOfSum_iff c n k ℓ).mp hℓ⟩).1) ?_ ?_ ?_
    · intro ℓ hℓ; have hp := (coloredLehmerDecompEquiv c n k hc
        ⟨ℓ, (mem_coloredLehmerCodeOfSum_iff c n k ℓ).mp hℓ⟩).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (hp.1 i)⟩, hp.2⟩
    · exact fun _ _ _ _ heq ↦
        congrArg Subtype.val ((coloredLehmerDecompEquiv c n k hc).injective (Subtype.ext heq))
    · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpProd, hsum⟩
      have hp2 : ∀ i : Fin n, p.2 i < c := fun i ↦
        Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_product.mp hpProd).2 i)
      let q := (coloredLehmerDecompEquiv c n k hc).symm ⟨p, hp2, hsum⟩
      exact ⟨q.1, (mem_coloredLehmerCodeOfSum_iff c n k q.1).mpr q.2, congrArg (fun x ↦ x.1)
        ((coloredLehmerDecompEquiv c n k hc).apply_symm_apply ⟨p, hp2, hsum⟩)⟩
  have hmaps : ∀ p ∈ S, (∑ i : Fin n, p.2 i) ∈
      (Finset.range (k + 1)).filter (fun b ↦ c ∣ k - b) := fun p hp ↦ by
    have hsum := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨∑ i : Fin n, p.1.1 i, by omega⟩⟩
  rw [hcard_eq, Finset.card_eq_sum_card_fiberwise hmaps]; refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb_lt : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
  have hmul : c * ((k - b) / c) = k - b := Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2
  have hfib : (S.filter fun p ↦ ∑ i : Fin n, p.2 i = b).card =
      ((boundedCompositions c n b) ×ˢ (lehmerCodeOfSum n ((k - b) / c))).card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpS, hpb⟩
      rcases Finset.mem_filter.mp hpS with ⟨hpProd, hsum⟩
      have hp2 := Fintype.mem_piFinset.mp (Finset.mem_product.mp hpProd).2
      exact Finset.mem_product.mpr
        ⟨(mem_boundedCompositions_iff c n b p.2).mpr ⟨fun i ↦ Finset.mem_range.mp (hp2 i), hpb⟩,
         (mem_lehmerCodeOfSum_iff n ((k - b) / c) p.1).mpr (Nat.mul_left_cancel hc
           (by omega : c * (∑ i : Fin n, p.1.1 i) = c * ((k - b) / c)))⟩
    · exact fun _ _ _ _ heq ↦ Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
    · rintro ⟨x, a⟩ hx; rcases Finset.mem_product.mp hx with ⟨hxB, haL⟩
      rcases (mem_boundedCompositions_iff c n b x).mp hxB with ⟨hxlt, hxsum⟩
      have hasum := (mem_lehmerCodeOfSum_iff n ((k - b) / c) a).mp haL
      refine ⟨(a, x), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_univ a, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (hxlt i)⟩,
        by rw [hasum, hmul, hxsum]; omega⟩, hxsum⟩, rfl⟩
  rw [hfib, Finset.card_product]

/-- Generating-function coefficient formula for the colored Mahonian numbers (`1 ≤ c`):
$i_c(n, k) = \sum_{c a + b = k} |\mathbf{Com}_{n,b}^{<c}| \cdot |\mathcal{L}_{n,a}|$. -/
theorem coloredMahonian_eq_sum_boundedCompositions (c n k : ℕ) (hc : 1 ≤ c) :
    coloredMahonian c n k =
      ∑ b ∈ (Finset.range (k + 1)).filter (fun b ↦ c ∣ k - b),
        (boundedCompositions c n b).card * (lehmerCodeOfSum n ((k - b) / c)).card := by
  rw [coloredMahonian_eq_coeff c n k hc, prod_qInt_mul_eq_pow_mul_prod,
    ← sum_card_boundedCompositions_mul_pow Polynomial.X c n hc,
    ← sum_classicalMahonian_mul_pow (Polynomial.X ^ c) n, Polynomial.coeff_mul]
  let P : Polynomial ℕ := ∑ b ∈ Finset.range (n * (c - 1) + 1),
    ((boundedCompositions c n b).card : Polynomial ℕ) * Polynomial.X ^ b
  let Q : Polynomial ℕ := ∑ a ∈ Finset.range (n.choose 2 + 1),
    (classicalMahonian n a : Polynomial ℕ) * (Polynomial.X ^ c) ^ a
  have hPcoeff : ∀ b : ℕ, P.coeff b = (boundedCompositions c n b).card := fun b ↦ by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow]
    by_cases hb : b < n * (c - 1) + 1
    · simp [hb]
    · rw [Finset.sum_eq_zero, boundedCompositions_eq_empty_of_lt (by omega), Finset.card_empty]
      intro j hj; have := Finset.mem_range.mp hj; rw [ite_eq_right (fun _ ↦ by omega), mul_zero]
  have hQcoeff : ∀ m : ℕ, Q.coeff m =
      if c ∣ m then (lehmerCodeOfSum n (m / c)).card else 0 := fun m ↦ by
    simp only [Q, ← pow_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_natCast_mul,
      Polynomial.coeff_X_pow]
    by_cases hm : c ∣ m
    · rw [ite_eq_left hm, card_lehmerCodeOfSum]; have hmc := Nat.mul_div_cancel' hm
      by_cases hdiv : m / c < n.choose 2 + 1
      · rw [Finset.sum_eq_single (m / c)]
        · rw [hmc, ite_eq_left rfl, mul_one, Nat.cast_id]
        · exact fun a _ ha ↦ by
            rw [ite_eq_right (fun he ↦ ha (Nat.mul_left_cancel hc (he.symm.trans hmc.symm))),
              mul_zero]
        · exact fun hmem ↦ absurd (Finset.mem_range.mpr hdiv) hmem
      · rw [Finset.sum_eq_zero, classicalMahonian_eq_zero_of_lt (by omega)]
        intro a ha; have := Finset.mem_range.mp ha
        exact mul_eq_zero_of_right _ (ite_eq_right fun he ↦ by
          have : a = m / c := Nat.mul_left_cancel hc (he.symm.trans hmc.symm); omega)
    · rw [ite_eq_right hm]
      exact Finset.sum_eq_zero fun a _ ↦ mul_eq_zero_of_right _ (ite_eq_right fun he ↦ hm ⟨a, he⟩)
  change (∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * Q.coeff x.2) = _
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun b m ↦ P.coeff b * Q.coeff m) k]
  simp_rw [hPcoeff, hQcoeff, mul_ite, mul_zero]; rw [Finset.sum_filter]

/-- Main enumeration theorem: $|\mathcal{L}_{n,k}^{(c)}| = i_c(n, k)$ for all `c, n, k : ℕ`. -/
theorem card_coloredLehmerCodeOfSum (c n k : ℕ) :
    (coloredLehmerCodeOfSum c n k).card = coloredMahonian c n k := by
  rw [coloredMahonian_def, coloredInvFinset_def]
  refine Finset.card_bij (fun ℓ _ ↦ (coloredPermEquivColoredLehmerCode c n).symm ℓ) ?_ ?_ ?_
  · intro ℓ hℓ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [coloredInv_coloredPermEquivColoredLehmerCode_symm,
        (mem_coloredLehmerCodeOfSum_iff c n k ℓ).mp hℓ]⟩
  · exact fun _ _ _ _ heq ↦ (coloredPermEquivColoredLehmerCode c n).symm.injective heq
  · intro σ hσ
    exact ⟨coloredPermEquivColoredLehmerCode c n σ, (mem_coloredLehmerCodeOfSum_iff c n k _).mpr (by
      rw [sum_coloredPermEquivColoredLehmerCode]; exact (Finset.mem_filter.mp hσ).2),
      (coloredPermEquivColoredLehmerCode c n).symm_apply_apply σ⟩

/-- Balls-in-boxes count at $c = 2$: ways to place `k` balls in `n` boxes of capacity `2i - 1`
equals $i_2(n, k)$. -/
theorem card_filter_coloredLehmerCodeFinset_two (n k : ℕ) :
    ((coloredLehmerCodeFinset 2 n).filter fun ℓ ↦ ∑ i : Fin n, ℓ i = k).card =
      coloredMahonian 2 n k := by
  rw [card_filter_coloredLehmerCodeFinset_eq, card_coloredLehmerCodeOfSum]

end BoundedCompositionsAndTheorem

section AltColoredInv

variable {n : ℕ}

/-- The alternative colored inversion statistic $\widetilde{\mathrm{inv}}_c(\sigma) =
c \cdot \mathrm{inv}(|\sigma|) + \mathrm{col}(\sigma)$. -/
def altColoredInv (c : ℕ) (σ : ColoredPerm c n) : ℕ := c * invCount σ.perm + σ.colorSum

theorem altColoredInv_def (c : ℕ) (σ : ColoredPerm c n) :
    altColoredInv c σ = c * invCount σ.perm + σ.colorSum := by rfl

@[simp, grind =] theorem altColoredInv_one_left (σ : ColoredPerm 1 n) :
    altColoredInv 1 σ = invCount σ.perm := by simp [altColoredInv_def, colorSum_def]

@[simp, grind =] theorem altColoredInv_one (c : ℕ) [NeZero c] (n : ℕ) :
    altColoredInv c (1 : ColoredPerm c n) = 0 := by simp [altColoredInv_def]

@[simp, grind =] theorem altColoredInv_zero (c : ℕ) (σ : ColoredPerm c 0) :
    altColoredInv c σ = 0 := by simp [altColoredInv_def, colorSum_def]

/-- Equidistribution of `altColoredInv c` and `coloredInv` as $q$-generating polynomials. -/
theorem sum_pow_altColoredInv_eq {R : Type*} [CommSemiring R] (q : R) (c n : ℕ) :
    (∑ σ : ColoredPerm c n, q ^ altColoredInv c σ) = ∑ σ : ColoredPerm c n, q ^ σ.coloredInv := by
  rw [← (equivProd c n).symm.sum_comp]
  simp_rw [equivProd_symm_apply, altColoredInv_def, colorSum_def, pow_add, Fintype.sum_prod_type]
  have hcol : ∀ π : Equiv.Perm (Fin n),
      (∑ col : Fin n → Fin c, q ^ (c * invCount π) * q ^ ∑ i : Fin n, (col i).val) =
        q ^ (c * invCount π) * (QAnalogue.qInt q c) ^ n := fun π ↦ by
    rw [← Finset.mul_sum]; congr 1; simp_rw [← Finset.prod_pow_eq_pow_sum]
    have hprod := Fintype.prod_sum (fun (_i : Fin n) (j : Fin c) ↦ q ^ j.val)
    rw [← hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [Fin.sum_univ_eq_sum_range (fun j ↦ q ^ j) c, ← QAnalogue.qInt_def]
  simp_rw [hcol, ← Finset.sum_mul, pow_mul, sum_pow_invCount,
    mul_comm _ ((QAnalogue.qInt q c) ^ n), ← prod_qInt_mul_eq_pow_mul_prod, ← sum_pow_coloredInv]

/-- Equidistribution of `altColoredInv c` and `coloredInv` on every fiber `= k`. -/
theorem card_filter_altColoredInv_eq (c n k : ℕ) :
    (Finset.univ.filter fun σ : ColoredPerm c n ↦ altColoredInv c σ = k).card =
      coloredMahonian c n k := by
  have h := congrArg (fun p : Polynomial ℕ ↦ p.coeff k)
    (sum_pow_altColoredInv_eq (Polynomial.X : Polynomial ℕ) c n)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow] at h
  simp_rw [@eq_comm ℕ k] at h
  simpa only [Finset.card_filter, coloredMahonian_def, coloredInvFinset_def] using h

/-- Explicit bijection `ColoredPerm c n ≃ ColoredLehmerCode c n` sending `σ` to
`c * L(|σ|) + col(σ)`, transporting `altColoredInv c` to the entry sum (`1 ≤ c`). -/
def altColoredPermEquivColoredLehmerCode (c n : ℕ) (hc : 1 ≤ c) :
    ColoredPerm c n ≃ ColoredLehmerCode c n where
  toFun σ :=
    ⟨fun i ↦ c * (permEquivLehmerCode n σ.perm).1 i + (σ.col i).val, fun i ↦ by
      have ha : (permEquivLehmerCode n σ.perm).1 i + 1 ≤ i.val + 1 :=
        (permEquivLehmerCode n σ.perm).2 i
      calc c * (permEquivLehmerCode n σ.perm).1 i + (σ.col i).val
          < c * (permEquivLehmerCode n σ.perm).1 i + c :=
            Nat.add_lt_add_left (σ.col i).isLt _
        _ = c * ((permEquivLehmerCode n σ.perm).1 i + 1) := by ring
        _ ≤ c * (i.val + 1) := Nat.mul_le_mul_left c ha⟩
  invFun ℓ :=
    { perm := (permEquivLehmerCode n).symm
        ⟨fun i ↦ ℓ.1 i / c, fun i ↦ Nat.div_lt_of_lt_mul (ℓ.2 i)⟩
      col := fun i ↦ ⟨ℓ.1 i % c, Nat.mod_lt _ hc⟩ }
  left_inv σ := by
    refine ColoredPerm.ext ?_ (funext fun i ↦ Fin.ext ?_)
    · have hsub : (⟨fun i ↦ (c * (permEquivLehmerCode n σ.perm).1 i + (σ.col i).val) / c,
          fun i ↦ by
            dsimp only; rw [Nat.mul_add_div hc, Nat.div_eq_of_lt (σ.col i).isLt, add_zero]
            exact (permEquivLehmerCode n σ.perm).2 i⟩ : LehmerCode n) =
          permEquivLehmerCode n σ.perm := by
        refine Subtype.ext (funext fun i ↦ ?_)
        dsimp only; rw [Nat.mul_add_div hc, Nat.div_eq_of_lt (σ.col i).isLt, add_zero]
      dsimp only; rw [hsub, (permEquivLehmerCode n).symm_apply_apply]
    · dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (σ.col i).isLt]
  right_inv ℓ := by
    rcases ℓ with ⟨ℓ, hℓ⟩; apply Subtype.ext; funext i; dsimp only
    let a : LehmerCode n := ⟨fun j ↦ ℓ j / c, fun j ↦ Nat.div_lt_of_lt_mul (hℓ j)⟩
    have ha : (permEquivLehmerCode n ((permEquivLehmerCode n).symm a)).1 i = a.1 i :=
      congrArg (fun x : LehmerCode n ↦ x.1 i) ((permEquivLehmerCode n).apply_symm_apply a)
    rw [ha]; exact Nat.div_add_mod _ _

/-- `altColoredPermEquivColoredLehmerCode` transports `altColoredInv c` to the entry sum. -/
theorem sum_altColoredPermEquivColoredLehmerCode_eq (c n : ℕ) (hc : 1 ≤ c)
    (σ : ColoredPerm c n) :
    ∑ i : Fin n, (altColoredPermEquivColoredLehmerCode c n hc σ).1 i = altColoredInv c σ := by
  have h : (altColoredPermEquivColoredLehmerCode c n hc σ).1 =
      fun i ↦ c * (permEquivLehmerCode n σ.perm).1 i + (σ.col i).val := rfl
  rw [h]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_permEquivLehmerCode_eq_invCount, ← colorSum_def, ← altColoredInv_def]

end AltColoredInv

section Section2Examples

private noncomputable def poly23 : Polynomial ℕ :=
  1 + 3 * Polynomial.X + 5 * Polynomial.X ^ 2 + 7 * Polynomial.X ^ 3 + 8 * Polynomial.X ^ 4 +
    8 * Polynomial.X ^ 5 + 7 * Polynomial.X ^ 6 + 5 * Polynomial.X ^ 7 + 3 * Polynomial.X ^ 8 +
    Polynomial.X ^ 9

private lemma prod_qInt_two_three :
    (∏ i ∈ Finset.Icc 1 3, QAnalogue.qInt (Polynomial.X : Polynomial ℕ) (i * 2)) = poly23 := by
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := rfl
  rw [hIcc, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [poly23, Nat.reduceMul, QAnalogue.qInt_def, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private lemma qInt_two_four_six_eight_coeff_five :
    (∏ i ∈ Finset.Icc 1 4, QAnalogue.qInt (Polynomial.X : Polynomial ℕ) (i * 2)).coeff 5 = 32 := by
  rw [Finset.prod_Icc_succ_top (by decide : 1 ≤ 4), prod_qInt_two_three, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ poly23.coeff a * (QAnalogue.qInt (Polynomial.X : Polynomial ℕ) 8).coeff b) 5]
  have hq : ∀ m ∈ Finset.range 6,
      (QAnalogue.qInt (Polynomial.X : Polynomial ℕ) 8).coeff (5 - m) = 1 := fun m hm ↦ by
    have hm' := Finset.mem_range.mp hm
    rw [QAnalogue.qInt_def, Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single (5 - m) (fun _ _ hb ↦ by simp [hb.symm])
      (fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem)]; simp
  rw [Finset.sum_congr rfl fun m hm ↦ by rw [hq m hm, mul_one]]
  simp [poly23, Finset.sum_range_succ, Polynomial.coeff_one, Polynomial.coeff_X]

/-- Verification of $|\mathcal{L}_{4,5}^{(2)}| = 32$. -/
theorem coloredLehmerCodeOfSum_two_four_five_card : (coloredLehmerCodeOfSum 2 4 5).card = 32 := by
  rw [card_coloredLehmerCodeOfSum, coloredMahonian_eq_coeff 2 4 5 (by omega),
    qInt_two_four_six_eight_coeff_five]

/-- Membership witness `0005` in $\mathcal{L}_{4,5}^{(2)}$. -/
theorem witness_0005_mem :
    (⟨![0, 0, 0, 5], by decide⟩ : ColoredLehmerCode 2 4) ∈ coloredLehmerCodeOfSum 2 4 5 := by
  rw [mem_coloredLehmerCodeOfSum_iff]; decide

/-- Membership witness `1310` in $\mathcal{L}_{4,5}^{(2)}$. -/
theorem witness_1310_mem :
    (⟨![1, 3, 1, 0], by decide⟩ : ColoredLehmerCode 2 4) ∈ coloredLehmerCodeOfSum 2 4 5 := by
  rw [mem_coloredLehmerCodeOfSum_iff]; decide

/-- Non-membership witness `0004` outside $\mathcal{L}_{4,5}^{(2)}$. -/
theorem witness_0004_notMem :
    (⟨![0, 0, 0, 4], by decide⟩ : ColoredLehmerCode 2 4) ∉ coloredLehmerCodeOfSum 2 4 5 := by
  rw [mem_coloredLehmerCodeOfSum_iff]; decide

/-- Distribution `[1, 3, 5, 7, 8, 8, 7, 5, 3, 1]` of `coloredInv` on `ColoredPerm 2 3`. -/
theorem coloredMahonian_two_three_table :
    List.map (coloredMahonian 2 3) (List.range 10) = [1, 3, 5, 7, 8, 8, 7, 5, 3, 1] := by
  have hk : ∀ k : ℕ, coloredMahonian 2 3 k = poly23.coeff k := fun k ↦ by
    rw [coloredMahonian_eq_coeff 2 3 k (by omega), prod_qInt_two_three]
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.nil_append, List.append_assoc, List.singleton_append, hk]
  simp [poly23, Polynomial.coeff_one, Polynomial.coeff_X]

/-- Distribution `[1, 3, 5, 7, 8, 8, 7, 5, 3, 1]` of `altColoredInv 2` on `ColoredPerm 2 3`. -/
theorem altColoredInv_two_three_table :
    List.map (fun k ↦ (Finset.univ.filter fun σ : ColoredPerm 2 3 ↦ altColoredInv 2 σ = k).card)
      (List.range 10) = [1, 3, 5, 7, 8, 8, 7, 5, 3, 1] := by
  simp_rw [card_filter_altColoredInv_eq]; exact coloredMahonian_two_three_table

end Section2Examples

end ColoredPerm

end Papers.arxiv_2505_01550
