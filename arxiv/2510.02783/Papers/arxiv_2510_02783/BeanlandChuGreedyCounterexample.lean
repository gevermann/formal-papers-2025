module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shiliaev, "On Unconditionality and
   Higher-Order Schreier Unconditionality", arXiv:2510.02783, https://arxiv.org/abs/2510.02783.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02783.SchreierBlockWeights
public import Papers.arxiv_2510_02783.FamilyBases
public import PaperLib.Analysis.GreedyBasis.SequenceCompletion
public import PaperLib.Analysis.GreedyBasis.Characterizations

/-!
# Beanland–Chu Greedy Counterexample for Fixed-Order Schreier Levels

Formalizes the greedy part of Lemma 1.3(2) (`main.tex:239`, citing Beanland and Chu,
*Canad. J. Math.* **76** (2024), Theorem 1.11): for every approximating system `sys` and countable
ordinal $\alpha < \omega_1$, there exists a Banach space with a normalized $1$-unconditional
Markushevich basis that is $S_{\alpha + n}$-greedy for every $n \in \mathbb{N}$, yet is not greedy.

The Banach space is realized as `GreedyBasis.NullSolidSeq ℝ Φ` for an admissible weight family `Φ`
combining coordinate point evaluations with disjoint scaled Schreier weight blocks built from
`exists_schreier_block_weights`. Every $E \in S_{\alpha + n}$ has unsigned indicator norm bounded
by $\max(1, n)$, which together with $1$-lattice unconditionality yields
$(1 + \max(1, n))$-$S_{\alpha + n}$-greediness, whereas full block intervals $I_k$ have norm at
least $k + 1$ while picking one coordinate per subsequent block gives an equal-cardinality set of
norm at most $1$, violating democracy and hence greediness.

## Main declarations

- `exists_basis_schreierSucc_not_greedy`: normalized $1$-unconditional Markushevich basis of a
  Banach space that is $S_{\alpha + n}$-greedy for all $n \in \mathbb{N}$ yet not greedy.

## Source correspondence

- `main.tex:235-241` (`\cite[Theorem 1.11]{Chu_1}`): `exists_basis_schreierSucc_not_greedy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_02783

open Filter Finset Function Set
open scoped Ordinal Topology

section GreedyCounterexample

private lemma add_nat_lt_omega1 {α : Ordinal.{0}} (hα : α < ω₁) (k : ℕ) :
    α + (k : Ordinal.{0}) < ω₁ := by
  rw [← Cardinal.ord_aleph 1, Cardinal.lt_ord] at hα ⊢
  rw [Ordinal.card_add]
  exact Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1) hα (by simp)

private noncomputable def gStepBlock (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (M k : ℕ) : Σ L : ℕ, Fin L → ℝ :=
  let h := exists_schreier_block_weights sys (add_nat_lt_omega1 hα k) M k
  ⟨h.choose, h.choose_spec.choose⟩

private noncomputable def gBlockRec (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁) :
    ℕ → ℕ × (Σ L : ℕ, Fin L → ℝ)
  | 0 => ⟨0, gStepBlock sys hα 0 0⟩
  | k + 1 =>
    let prev := gBlockRec sys hα k
    let M' := prev.1 + prev.2.1
    ⟨M', gStepBlock sys hα M' (k + 1)⟩

private noncomputable def gStart (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (k : ℕ) : ℕ :=
  (gBlockRec sys hα k).1

private noncomputable def gLen (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (k : ℕ) : ℕ :=
  (gBlockRec sys hα k).2.1

private noncomputable def gWeight (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (k : ℕ) : Fin (gLen sys hα k) → ℝ :=
  (gBlockRec sys hα k).2.2

private lemma gStart_succ (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁) (k : ℕ) :
    gStart sys hα (k + 1) = gStart sys hα k + gLen sys hα k := rfl

private lemma gBlock_spec (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁) (k : ℕ) :
    1 ≤ gLen sys hα k ∧
    (∀ i, 0 ≤ gWeight sys hα k i) ∧
    (∑ i, gWeight sys hα k i = 1) ∧
    (∀ E ∈ SchreierFamily sys (α + (k : Ordinal.{0})),
      ∑ i : Fin (gLen sys hα k),
        (if gStart sys hα k + i.1 ∈ E then gWeight sys hα k i else 0) ≤
        1 / ((k : ℝ) + 1)) := by
  cases k with
  | zero =>
    exact (exists_schreier_block_weights sys (add_nat_lt_omega1 hα 0) 0 0).choose_spec.choose_spec
  | succ k =>
    let prev := gBlockRec sys hα k
    exact (exists_schreier_block_weights sys (add_nat_lt_omega1 hα (k + 1))
      (prev.1 + prev.2.1) (k + 1)).choose_spec.choose_spec

private lemma gStart_strictMono (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁) :
    StrictMono (gStart sys hα) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [gStart_succ]
  have hL := (gBlock_spec sys hα k).1
  omega

private def gUnitWeight (m n : ℕ) : ℝ :=
  if n = m then 1 else 0

private noncomputable def gScaledWeight (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (k n : ℕ) : ℝ :=
  if h : gStart sys hα k ≤ n ∧ n < gStart sys hα k + gLen sys hα k then
    ((k : ℝ) + 1) * gWeight sys hα k ⟨n - gStart sys hα k, by omega⟩
  else 0

private lemma gScaledWeight_nonneg (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (k n : ℕ) : 0 ≤ gScaledWeight sys hα k n := by
  unfold gScaledWeight
  split_ifs with h
  · exact mul_nonneg (by positivity) ((gBlock_spec sys hα k).2.1 _)
  · exact le_rfl

private lemma gScaledWeight_le_one (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (k n : ℕ) : gScaledWeight sys hα k n ≤ 1 := by
  unfold gScaledWeight
  split_ifs with h
  · have hspec := gBlock_spec sys hα k
    let i : Fin (gLen sys hα k) := ⟨n - gStart sys hα k, by omega⟩
    have hi_eq : gStart sys hα k + i.1 = n := by dsimp only [i]; omega
    have hsingle := hspec.2.2.2 {n} (singleton_mem_schreierFamily sys n _)
    have hle : gWeight sys hα k i ≤
        ∑ j : Fin (gLen sys hα k),
          (if gStart sys hα k + j.1 ∈ ({n} : Finset ℕ) then gWeight sys hα k j else 0) := by
      have hterm : (if gStart sys hα k + i.1 ∈ ({n} : Finset ℕ) then gWeight sys hα k i else 0) =
          gWeight sys hα k i := by simp [hi_eq]
      rw [← hterm]
      exact Finset.single_le_sum
        (f := fun j : Fin (gLen sys hα k) ↦
          if gStart sys hα k + j.1 ∈ ({n} : Finset ℕ) then gWeight sys hα k j else 0)
        (fun j _ ↦ by split_ifs <;> [exact hspec.2.1 j; exact le_rfl]) (Finset.mem_univ i)
    have hw_le : gWeight sys hα k i ≤ 1 / ((k : ℝ) + 1) := hle.trans hsingle
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc ((k : ℝ) + 1) * gWeight sys hα k i
        ≤ ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) := by gcongr
      _ = 1 := by field_simp [hk_pos.ne']
  · exact zero_le_one

private noncomputable def gWeightFamily (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁) :
    GreedyBasis.WeightFamily where
  carrier := Set.range gUnitWeight ∪ Set.range (gScaledWeight sys hα)
  nonneg := by
    rintro w (⟨m, rfl⟩ | ⟨k, rfl⟩) n
    · dsimp only [gUnitWeight]; split_ifs <;> norm_num
    · exact gScaledWeight_nonneg sys hα k n
  finite_support := by
    rintro w (⟨m, rfl⟩ | ⟨k, rfl⟩)
    · refine (Set.finite_singleton m).subset fun n hn ↦ ?_
      rw [Set.mem_singleton_iff]
      by_contra hne
      exact hn (by simp [gUnitWeight, hne])
    · refine (Finset.range (gStart sys hα k + gLen sys hα k)).finite_toSet.subset fun n hn ↦ ?_
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      exact hn (by unfold gScaledWeight; simp [hge])
  exists_lower_bound := ⟨1, one_pos, fun m ↦
    ⟨gUnitWeight m, Or.inl ⟨m, rfl⟩, by simp [gUnitWeight]⟩⟩
  bddAbove_pointwise := ⟨1, one_pos, by
    rintro w (⟨m, rfl⟩ | ⟨k, rfl⟩) n
    · dsimp only [gUnitWeight]; split_ifs <;> norm_num
    · exact gScaledWeight_le_one sys hα k n⟩

private lemma weightPair_gUnitWeight (m : ℕ) (x : ℕ → ℝ) :
    GreedyBasis.weightPair (gUnitWeight m) x = ‖x m‖ := by
  rw [GreedyBasis.weightPair_eq_sum_of_support_subset _ _ {m}
    (Or.inl fun n hn ↦ by simp [gUnitWeight, Finset.notMem_singleton.mp hn])]
  simp [gUnitWeight]

private lemma weightPair_gScaledWeight (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (k : ℕ) (x : ℕ → ℝ) :
    GreedyBasis.weightPair (gScaledWeight sys hα k) x =
      ((k : ℝ) + 1) * ∑ i : Fin (gLen sys hα k),
        gWeight sys hα k i * ‖x (gStart sys hα k + i.1)‖ := by
  let f : Fin (gLen sys hα k) ↪ ℕ :=
    ⟨fun i ↦ gStart sys hα k + i.1, fun i j hij ↦ Fin.ext (by dsimp only at hij; omega)⟩
  have hf : ∀ i : Fin (gLen sys hα k), f i = gStart sys hα k + i.1 := fun _ ↦ rfl
  rw [GreedyBasis.weightPair_eq_sum_of_support_subset _ _ (Finset.univ.map f)
    (Or.inl fun n hn ↦ ?_), Finset.sum_map, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmem : gStart sys hα k ≤ gStart sys hα k + i.1 ∧
        gStart sys hα k + i.1 < gStart sys hα k + gLen sys hα k := ⟨Nat.le_add_right _ _, by omega⟩
    have hsub : (⟨gStart sys hα k + i.1 - gStart sys hα k, by omega⟩ : Fin (gLen sys hα k)) = i :=
      Fin.ext (by simp)
    rw [hf, gScaledWeight, dite_eq_left hmem, hsub, mul_assoc]
  · unfold gScaledWeight
    rw [dite_eq_right]
    rintro ⟨h1, h2⟩
    refine hn (Finset.mem_map.mpr ⟨⟨n - gStart sys hα k, by omega⟩, Finset.mem_univ _, ?_⟩)
    rw [hf]; dsimp only; omega

private lemma weightPair_gScaledWeight_uind (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (k : ℕ) (E : Finset ℕ) :
    GreedyBasis.weightPair (gScaledWeight sys hα k)
        ((GreedyBasis.NullSolidSeq.markushevichBasis ℝ (gWeightFamily sys hα)).unsignedIndicatorSum
          E) =
      ((k : ℝ) + 1) * ∑ i : Fin (gLen sys hα k),
        (if gStart sys hα k + i.1 ∈ E then gWeight sys hα k i else 0) := by
  rw [weightPair_gScaledWeight]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [GreedyBasis.NullSolidSeq.markushevichBasis_unsignedIndicatorSum_apply]
  split_ifs <;> simp

private lemma norm_uind_le_of_mem_schreier (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    {n : ℕ} {E : Finset ℕ} (hE : E ∈ SchreierFamily sys (α + (n : Ordinal.{0}))) :
    ‖(GreedyBasis.NullSolidSeq.markushevichBasis ℝ (gWeightFamily sys hα)).unsignedIndicatorSum
        E‖ ≤ max 1 (n : ℝ) := by
  rw [GreedyBasis.NullSolidSeq.norm_le_iff]
  rintro w (⟨m, rfl⟩ | ⟨k, rfl⟩)
  · rw [weightPair_gUnitWeight,
      GreedyBasis.NullSolidSeq.markushevichBasis_unsignedIndicatorSum_apply]
    split_ifs
    · simp
    · rw [norm_zero]; exact zero_le_one.trans (le_max_left _ _)
  · rw [weightPair_gScaledWeight_uind]
    have hspec := gBlock_spec sys hα k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    by_cases hnk : n ≤ k
    · have hEk : E ∈ SchreierFamily sys (α + (k : Ordinal.{0})) :=
        schreierFamily_add_nat_mono sys hnk Subset.rfl hE
      have hbound := hspec.2.2.2 E hEk
      calc ((k : ℝ) + 1) * ∑ i : Fin (gLen sys hα k),
              (if gStart sys hα k + i.1 ∈ E then gWeight sys hα k i else 0)
          ≤ ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) := by gcongr
        _ = 1 := by field_simp [hk_pos.ne']
        _ ≤ max 1 (n : ℝ) := le_max_left _ _
    · have hsum_le : ∑ i : Fin (gLen sys hα k),
          (if gStart sys hα k + i.1 ∈ E then gWeight sys hα k i else 0) ≤ 1 := by
        calc ∑ i : Fin (gLen sys hα k),
                (if gStart sys hα k + i.1 ∈ E then gWeight sys hα k i else 0)
            ≤ ∑ i : Fin (gLen sys hα k), gWeight sys hα k i :=
              Finset.sum_le_sum fun i _ ↦ by split_ifs <;> [exact le_rfl; exact hspec.2.1 i]
          _ = 1 := hspec.2.2.1
      have hkn : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show k + 1 ≤ n by omega)
      calc ((k : ℝ) + 1) * ∑ i : Fin (gLen sys hα k),
              (if gStart sys hα k + i.1 ∈ E then gWeight sys hα k i else 0)
          ≤ ((k : ℝ) + 1) * 1 := by gcongr
        _ = (k : ℝ) + 1 := mul_one _
        _ ≤ (n : ℝ) := hkn
        _ ≤ max 1 (n : ℝ) := le_max_right _ _

private lemma isFamilyGreedyWith_schreierSucc (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (n : ℕ) :
    IsFamilyGreedyWith (GreedyBasis.NullSolidSeq.markushevichBasis ℝ (gWeightFamily sys hα))
      (SchreierFamily sys (α + (n : Ordinal.{0}))) (1 + max 1 (n : ℝ)) := by
  classical
  set Φ := gWeightFamily sys hα
  set b := GreedyBasis.NullSolidSeq.markushevichBasis ℝ Φ
  have hmax_pos : (0 : ℝ) < max 1 (n : ℝ) := zero_lt_one.trans_le (le_max_left _ _)
  refine (isFamilyGreedyWith_iff).mpr ⟨by linarith, fun x m Λ hcard hΛ A hAm hA a ↦ ?_⟩
  set z : GreedyBasis.NullSolidSeq ℝ Φ := x - ∑ i ∈ A, a i • b i
  set E : Finset ℕ := A \ Λ
  have hsum_zero : ∀ i ∉ A, (∑ j ∈ A, a j • b j) i = 0 := fun i hi ↦ by
    rw [GreedyBasis.NullSolidSeq.sum_apply]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [b, hne]
  have hz_eq : ∀ i ∉ A, z i = x i := fun i hi ↦ by
    simp [z, hsum_zero i hi]
  have hdecomp : x - b.proj Λ x =
      GreedyBasis.NullSolidSeq.mask (fun i ↦ i ∉ Λ ∧ i ∉ A) x +
        GreedyBasis.NullSolidSeq.mask (fun i ↦ i ∈ E) x := by
    ext i
    simp only [GreedyBasis.NullSolidSeq.sub_apply, GreedyBasis.NullSolidSeq.add_apply,
      GreedyBasis.NullSolidSeq.mask_apply,
      GreedyBasis.NullSolidSeq.markushevichBasis_proj_apply, E, Finset.mem_sdiff, b]
    by_cases hiΛ : i ∈ Λ <;> by_cases hiA : i ∈ A <;> simp [hiΛ, hiA]
  have hpart1 : ‖GreedyBasis.NullSolidSeq.mask (fun i ↦ i ∉ Λ ∧ i ∉ A) x‖ ≤ ‖z‖ := by
    refine GreedyBasis.NullSolidSeq.norm_mono fun i ↦ ?_
    rw [GreedyBasis.NullSolidSeq.mask_apply]
    split_ifs with h
    · rw [hz_eq i h.2]
    · rw [norm_zero]; exact norm_nonneg _
  have hpart2 : ‖GreedyBasis.NullSolidSeq.mask (fun i ↦ i ∈ E) x‖ ≤ max 1 (n : ℝ) * ‖z‖ := by
    by_cases hEne : E.Nonempty
    · have hBne : (Λ \ A).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hB
        have hsub : Λ ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp hB
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨j₀, hj₀⟩ := hBne
      have hj₀Λ : j₀ ∈ Λ := (Finset.mem_sdiff.mp hj₀).1
      have hj₀A : j₀ ∉ A := (Finset.mem_sdiff.mp hj₀).2
      set t : ℝ := E.sup' hEne (fun i ↦ ‖x i‖)
      have ht_nn : 0 ≤ t :=
        (norm_nonneg _).trans (Finset.le_sup' (fun i ↦ ‖x i‖) hEne.choose_spec)
      have ht_le_xj₀ : t ≤ ‖x j₀‖ := by
        refine Finset.sup'_le hEne _ fun i hi ↦ ?_
        have hiΛ : i ∉ Λ := (Finset.mem_sdiff.mp hi).2
        have hg := (b.isGreedySet_iff x Λ).mp hΛ j₀ hj₀Λ i hiΛ
        simpa [b] using hg
      have hxj₀_le_z : ‖x j₀‖ ≤ ‖z‖ := by
        rw [← hz_eq j₀ hj₀A, ← weightPair_gUnitWeight j₀ z]
        exact z.le_norm_of_mem (Or.inl ⟨j₀, rfl⟩)
      have ht_le_z : t ≤ ‖z‖ := ht_le_xj₀.trans hxj₀_le_z
      have hmask_le : ‖GreedyBasis.NullSolidSeq.mask (fun i ↦ i ∈ E) x‖ ≤
          ‖t • b.unsignedIndicatorSum E‖ := by
        refine GreedyBasis.NullSolidSeq.norm_mono fun i ↦ ?_
        rw [GreedyBasis.NullSolidSeq.mask_apply, GreedyBasis.NullSolidSeq.smul_apply,
          GreedyBasis.NullSolidSeq.markushevichBasis_unsignedIndicatorSum_apply]
        split_ifs with hi
        · rw [mul_one, show ‖t‖ = t by rw [Real.norm_eq_abs, abs_of_nonneg ht_nn]]
          exact Finset.le_sup' (fun j ↦ ‖x j‖) hi
        · rw [norm_zero]; exact norm_nonneg _
      have hE_mem : E ∈ SchreierFamily sys (α + (n : Ordinal.{0})) :=
        isHereditaryFamily_iff.mp (isHereditaryFamily_schreierFamily sys _) hA Finset.sdiff_subset
      have huind_le : ‖b.unsignedIndicatorSum E‖ ≤ max 1 (n : ℝ) :=
        norm_uind_le_of_mem_schreier sys hα hE_mem
      calc ‖GreedyBasis.NullSolidSeq.mask (fun i ↦ i ∈ E) x‖
          ≤ ‖t • b.unsignedIndicatorSum E‖ := hmask_le
        _ = ‖t‖ * ‖b.unsignedIndicatorSum E‖ := norm_smul t _
        _ = t * ‖b.unsignedIndicatorSum E‖ := by rw [Real.norm_eq_abs, abs_of_nonneg ht_nn]
        _ ≤ ‖z‖ * max 1 (n : ℝ) :=
            mul_le_mul ht_le_z huind_le (norm_nonneg _) (norm_nonneg _)
        _ = max 1 (n : ℝ) * ‖z‖ := mul_comm _ _
    · have hzero : GreedyBasis.NullSolidSeq.mask (fun i ↦ i ∈ E) x = 0 := by
        ext i
        have hi : i ∉ E := fun h ↦ hEne ⟨i, h⟩
        simp [hi]
      rw [hzero, norm_zero]
      exact mul_nonneg hmax_pos.le (norm_nonneg _)
  calc ‖x - b.proj Λ x‖
      = ‖GreedyBasis.NullSolidSeq.mask (fun i ↦ i ∉ Λ ∧ i ∉ A) x +
          GreedyBasis.NullSolidSeq.mask (fun i ↦ i ∈ E) x‖ := by rw [hdecomp]
    _ ≤ ‖GreedyBasis.NullSolidSeq.mask (fun i ↦ i ∉ Λ ∧ i ∉ A) x‖ +
          ‖GreedyBasis.NullSolidSeq.mask (fun i ↦ i ∈ E) x‖ := norm_add_le _ _
    _ ≤ ‖z‖ + max 1 (n : ℝ) * ‖z‖ := add_le_add hpart1 hpart2
    _ = (1 + max 1 (n : ℝ)) * ‖z‖ := by ring

private lemma not_isGreedy_gBasis (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁) :
    ¬(GreedyBasis.NullSolidSeq.markushevichBasis ℝ (gWeightFamily sys hα)).IsGreedy := by
  classical
  set Φ := gWeightFamily sys hα
  set b := GreedyBasis.NullSolidSeq.markushevichBasis ℝ Φ
  intro hgreedy
  have hsd : b.IsSuperDemocratic :=
    ((b.isGreedy_iff_isUnconditional_and_isSuperDemocratic
      (NormedSpace.IsQuasiNormedSpace.ofNormedSpace ℝ (GreedyBasis.NullSolidSeq ℝ Φ))).mp
      hgreedy).2
  obtain ⟨C, hCsd⟩ := b.isSuperDemocratic_iff.mp hsd
  obtain ⟨hC_pos, hdem⟩ := (b.isDemocraticWith_iff C).mp hCsd.isDemocraticWith
  let k : ℕ := Nat.ceil C + 1
  have hC_lt_k : C < (k : ℝ) + 1 := by
    have h1 : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    have h2 : (k : ℝ) = (Nat.ceil C : ℝ) + 1 := by dsimp only [k]; push_cast; rfl
    linarith
  let I_k : Finset ℕ := (Finset.range (gLen sys hα k)).image (fun i ↦ gStart sys hα k + i)
  let B_k : Finset ℕ := (Finset.range (gLen sys hα k)).image (fun r ↦ gStart sys hα (k + 1 + r))
  have hcard_eq : I_k.card = B_k.card := by
    have hinj1 : Function.Injective (fun i : ℕ ↦ gStart sys hα k + i) :=
      fun _ _ h ↦ by dsimp only at h; omega
    have hinj2 : Function.Injective (fun r : ℕ ↦ gStart sys hα (k + 1 + r)) :=
      (gStart_strictMono sys hα).injective.comp (fun _ _ h ↦ by omega)
    rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2]
  have hIk_ge : (k : ℝ) + 1 ≤ ‖b.unsignedIndicatorSum I_k‖ := by
    have hpair : GreedyBasis.weightPair (gScaledWeight sys hα k) (b.unsignedIndicatorSum I_k) =
        (k : ℝ) + 1 := by
      rw [weightPair_gScaledWeight_uind]
      have hall : ∀ i : Fin (gLen sys hα k), gStart sys hα k + i.1 ∈ I_k := fun i ↦
        Finset.mem_image.mpr ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩
      simp only [hall, ↓reduceIte, (gBlock_spec sys hα k).2.2.1, mul_one]
    rw [← hpair]
    exact (b.unsignedIndicatorSum I_k).le_norm_of_mem (Or.inr ⟨k, rfl⟩)
  have hBk_le : ‖b.unsignedIndicatorSum B_k‖ ≤ 1 := by
    rw [GreedyBasis.NullSolidSeq.norm_le_iff]
    rintro w (⟨m, rfl⟩ | ⟨j, rfl⟩)
    · rw [weightPair_gUnitWeight,
        GreedyBasis.NullSolidSeq.markushevichBasis_unsignedIndicatorSum_apply]
      split_ifs <;> norm_num
    · rw [weightPair_gScaledWeight_uind]
      have hspec := gBlock_spec sys hα j
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hpt : ∀ i : Fin (gLen sys hα j),
          (if gStart sys hα j + i.1 ∈ B_k then gWeight sys hα j i else 0) ≤
          (if gStart sys hα j + i.1 ∈ ({gStart sys hα j} : Finset ℕ) then
            gWeight sys hα j i else 0) := by
        intro i
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h1
          have hge : gStart sys hα j ≤ gStart sys hα (k + 1 + r) := by omega
          have hlt : gStart sys hα (k + 1 + r) < gStart sys hα (j + 1) := by
            rw [gStart_succ]; omega
          have hj_le : j ≤ k + 1 + r := (gStart_strictMono sys hα).le_iff_le.mp hge
          have hlt_j : k + 1 + r < j + 1 := (gStart_strictMono sys hα).lt_iff_lt.mp hlt
          have heq : k + 1 + r = j := by omega
          exact h2 (Finset.mem_singleton.mpr (by rw [← hr, heq]))
        · exact hspec.2.1 i
        · exact le_rfl
      have hsingle := hspec.2.2.2 {gStart sys hα j} (singleton_mem_schreierFamily sys _ _)
      calc ((j : ℝ) + 1) * ∑ i : Fin (gLen sys hα j),
              (if gStart sys hα j + i.1 ∈ B_k then gWeight sys hα j i else 0)
          ≤ ((j : ℝ) + 1) * ∑ i : Fin (gLen sys hα j),
              (if gStart sys hα j + i.1 ∈ ({gStart sys hα j} : Finset ℕ) then
                gWeight sys hα j i else 0) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i) hj_pos.le
        _ ≤ ((j : ℝ) + 1) * (1 / ((j : ℝ) + 1)) := by gcongr
        _ = 1 := by field_simp [hj_pos.ne']
  have hcontra := hdem I_k B_k hcard_eq.le
  have hle_C : (k : ℝ) + 1 ≤ C :=
    hIk_ge.trans (hcontra.trans (by nlinarith))
  linarith

/-- For every approximating system `sys` and countable ordinal `α < ω₁`, there exists a real
Banach space with a normalized `1`-unconditional Markushevich basis that is
`S_{α + n}`-greedy for every `n : ℕ`, yet is not greedy. -/
theorem exists_basis_schreierSucc_not_greedy
    (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (b : GreedyBasis.MarkushevichBasis ℝ X),
      (∀ n : ℕ, ‖b n‖ = 1) ∧
      b.IsUnconditional ∧
      (∀ n : ℕ, IsFamilyGreedy b (SchreierFamily sys (α + n))) ∧
      ¬b.IsGreedy := by
  set Φ := gWeightFamily sys hα
  set b := GreedyBasis.NullSolidSeq.markushevichBasis ℝ Φ
  refine ⟨GreedyBasis.NullSolidSeq ℝ Φ, inferInstance, inferInstance, inferInstance, b,
    ?_, ?_, ?_, not_isGreedy_gBasis sys hα⟩
  · intro n
    rw [GreedyBasis.NullSolidSeq.markushevichBasis_apply,
      GreedyBasis.NullSolidSeq.norm_single_one_eq]
    have hb := GreedyBasis.supWeightNorm_single_one_bounds (𝕜 := ℝ) Φ.valid (c₁ := 1) (c₂ := 1)
      (fun m ↦ ⟨gUnitWeight m, Or.inl ⟨m, rfl⟩, by simp [gUnitWeight]⟩)
      (by
        rintro w (⟨m, rfl⟩ | ⟨k, rfl⟩) j
        · dsimp only [gUnitWeight]; split_ifs <;> norm_num
        · exact gScaledWeight_le_one sys hα k j) n
    rw [GreedyBasis.supWeightNorm_single Φ.valid n 1, norm_one, one_mul] at hb
    exact le_antisymm hb.2 hb.1
  · exact b.isUnconditional_iff.mpr
      ⟨1, GreedyBasis.NullSolidSeq.markushevichBasis_isUnconditionalWith_one ℝ Φ⟩
  · intro n
    exact isFamilyGreedy_iff.mpr
      ⟨1 + max 1 (n : ℝ), isFamilyGreedyWith_schreierSucc sys hα n⟩

end GreedyCounterexample

end Papers.arxiv_2510_02783
