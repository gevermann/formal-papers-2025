module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titouan Carette, Daniela Cojocaru, Renaud
   Vilmart, "The decohered ZX-calculus", arXiv:2508.04296, https://arxiv.org/abs/2508.04296.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04296.DecZX.Combinators

/-!
# Soundness of the Decohered ZX-Calculus

This module proves soundness of the decohered ZX-calculus equational theory `DecZX.DiagramEq`
with respect to direct matrix semantics `DecZX.interp` (`main.tex:314-379`).

## Main results

- `DecZX.DiagramEq.sound`: Every derivable equality `DiagramEq D₁ D₂` implies
  `D₁.interp = D₂.interp`.
-/

public section

namespace Papers.arxiv_2508_04296

open scoped Matrix NNReal

namespace DecZX

/-! ### Shared basis, parity, and spider-evaluation helpers -/

private theorem sum_qubitBasis_one {M : Type*} [AddCommMonoid M] (f : QubitBasis 1 → M) :
    ∑ b : QubitBasis 1, f b = f 0 + f (fun _ ↦ 1) := by
  have hcard : (Finset.univ : Finset (QubitBasis 1)) = {0, (fun _ ↦ 1)} := by
    ext b
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases zmod2_eq_zero_or_one (b 0) with hb | hb
    · left; funext i; fin_cases i; exact hb
    · right; funext i; fin_cases i; exact hb
  have hne : (0 : QubitBasis 1) ≠ (fun _ ↦ 1) := fun h ↦ zero_ne_one (congr_fun h 0)
  rw [hcard, Finset.sum_pair hne]

private theorem sum_qubitBasis_zero {M : Type*} [AddCommMonoid M] (f : QubitBasis 0 → M) :
    ∑ b : QubitBasis 0, f b = f 0 := by
  rw [Finset.sum_eq_single (0 : QubitBasis 0)]
  · intro b _ hb; exact (hb (funext fun i ↦ Fin.elim0 i)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem parityZMod_eq_sum :
    ∀ {n : ℕ} (z : QubitBasis n), parityZMod z = ∑ i : Fin n, z i
  | 0, z => by simp [parityZMod_zero_dim]
  | n + 1, z => by
    rw [parityZMod_splitBasis (n := n) (m := 1) z, parityZMod_eq_sum, parityZMod_one,
      Fin.sum_univ_castSucc]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      have h : Fin.castAdd 1 i = i.castSucc := Fin.ext rfl
      rw [splitBasis_apply_fst, h]
    · rw [splitBasis_apply_snd]
      have h : Fin.natAdd n (0 : Fin 1) = Fin.last n := Fin.ext (by simp)
      rw [h]

private theorem parityZMod_permBasis {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : QubitBasis n) :
    parityZMod (permBasis σ z) = parityZMod z := by
  rw [parityZMod_eq_sum, parityZMod_eq_sum]
  simp only [permBasis_apply]
  exact Equiv.sum_comp σ.symm z

private theorem permBasis_eq_zero_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : QubitBasis n) :
    permBasis σ z = 0 ↔ z = 0 := by
  constructor
  · intro h; funext i
    have hi := congr_fun h (σ i)
    simp only [permBasis_apply, Equiv.symm_apply_apply, Pi.zero_apply] at hi
    exact hi
  · intro h; subst h; funext i; simp [permBasis_apply]

private theorem permBasis_eq_one_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : QubitBasis n) :
    permBasis σ z = (fun _ ↦ 1) ↔ z = (fun _ ↦ 1) := by
  constructor
  · intro h; funext i
    have hi := congr_fun h (σ i)
    simp only [permBasis_apply, Equiv.symm_apply_apply] at hi
    exact hi
  · intro h; subst h; funext i; simp [permBasis_apply]

private theorem mul_perm_detMatNNReal {n m : ℕ} (M : Matrix (QubitBasis m) (QubitBasis n) ℝ≥0)
    (σ : Equiv.Perm (Fin m)) (u : QubitBasis m) (z : QubitBasis n) :
    (detMatNNReal (permBasis σ) * M) u z = M (permBasis σ.symm u) z := by
  simp only [Matrix.mul_apply, detMatNNReal_apply]
  have hiff : ∀ w : QubitBasis m, u = permBasis σ w ↔ w = permBasis σ.symm u := by
    intro w
    constructor
    · intro h; funext i
      have hi := congr_fun h (σ i)
      simp only [permBasis_apply, Equiv.symm_apply_apply] at hi
      simp only [permBasis_apply, Equiv.symm_symm]
      exact hi.symm
    · intro h; funext i
      have hi := congr_fun h (σ.symm i)
      simp only [permBasis_apply, Equiv.symm_symm, Equiv.apply_symm_apply] at hi
      rw [permBasis_apply]
      exact hi.symm
  rw [Finset.sum_eq_single (permBasis σ.symm u)]
  · simp only [eq_true ((hiff _).mpr rfl), ↓reduceIte, one_mul]
  · intro w _ hw
    have hne : u ≠ permBasis σ w := fun h ↦ hw ((hiff w).mp h)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem zmod2_add_one_val (x : ZMod 2) : (x + 1).val = 1 - x.val := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · decide
  · decide

private theorem zmod2_one_add_one : (1 + 1 : ZMod 2) = 0 := by decide

private theorem zmod2_parity_sum (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private theorem castBasis_symm_rfl_apply {n : ℕ} (x : QubitBasis n) :
    (castBasis (rfl : n = n)).symm x = x := by
  funext i; rw [castBasis_symm_apply]; rfl

private theorem splitBasis_zero_right_fst_raw (n : ℕ) (x : QubitBasis n) :
    (splitBasis n 0 x).1 = x := by
  funext i; rw [splitBasis_apply_fst]; rfl

private theorem splitBasis_zero_one_snd (x : QubitBasis 1) :
    (splitBasis 0 1 x).2 = x := by
  funext i; rw [splitBasis_apply_snd]; congr 1; ext; simp

private theorem split11_symm_0 (a b : QubitBasis 1) : (splitBasis 1 1).symm (a, b) 0 = a 0 :=
  splitBasis_symm_apply_lt a b (0 : Fin 2) (by decide)

private theorem split11_symm_1 (a b : QubitBasis 1) : (splitBasis 1 1).symm (a, b) 1 = b 0 :=
  splitBasis_symm_apply_ge a b (1 : Fin 2) (by decide)

private theorem splitBasis_zero_right_fst (n : ℕ) (x : QubitBasis n) :
    (splitBasis n 0 ((castBasis (Nat.add_zero n)).symm x)).1 = x := by
  funext i; rw [splitBasis_apply_fst, castBasis_symm_apply]; rfl

private theorem splitBasis_zero_left_snd (n : ℕ) (x : QubitBasis n) :
    (splitBasis 0 n ((castBasis (Nat.zero_add n)).symm x)).2 = x := by
  funext i; rw [splitBasis_apply_snd, castBasis_symm_apply]; congr 1; ext; simp

private theorem splitBasis_symm_eq_zero_iff {k l : ℕ} (x : QubitBasis k) (y : QubitBasis l) :
    (splitBasis k l).symm (x, y) = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    refine ⟨funext fun i ↦ by simpa using congr_fun h (Fin.castAdd l i),
      funext fun i ↦ by simpa using congr_fun h (Fin.natAdd k i)⟩
  · rintro ⟨rfl, rfl⟩; funext i
    by_cases hi : i.val < k
    · rw [splitBasis_symm_apply_lt _ _ _ hi]; rfl
    · rw [splitBasis_symm_apply_ge _ _ _ (by omega)]; rfl

private theorem splitBasis_symm_eq_one_iff {k l : ℕ} (x : QubitBasis k) (y : QubitBasis l) :
    (splitBasis k l).symm (x, y) = (fun _ ↦ 1) ↔ x = (fun _ ↦ 1) ∧ y = (fun _ ↦ 1) := by
  constructor
  · intro h
    refine ⟨funext fun i ↦ by simpa using congr_fun h (Fin.castAdd l i),
      funext fun i ↦ by simpa using congr_fun h (Fin.natAdd k i)⟩
  · rintro ⟨rfl, rfl⟩; funext i
    by_cases hi : i.val < k
    · rw [splitBasis_symm_apply_lt _ _ _ hi]
    · rw [splitBasis_symm_apply_ge _ _ _ (by omega)]

private theorem two_pow_half_mul (n₁ n₂ : ℕ) :
    ((2 : ℝ≥0) ^ (1 + n₂) / 2) * ((2 : ℝ≥0) ^ n₁ / 2) = (2 : ℝ≥0) ^ (n₁ + n₂) / 2 := by
  rw [pow_add, pow_one, mul_div_assoc', mul_comm (2 : ℝ≥0) ((2 : ℝ≥0) ^ n₂),
    mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ≥0) ≠ 0), pow_add]
  ring

private theorem cap_bend_split_fst {m : ℕ} (u : QubitBasis m) (c₀ c₁ : QubitBasis 1) :
    (splitBasis (m + 1) 1 ((splitBasis m 2).symm (u, (splitBasis 1 1).symm (c₀, c₁)))).1 =
      (splitBasis m 1).symm (u, c₀) := by
  funext i
  rw [splitBasis_apply_fst]
  by_cases hi : i.val < m
  · rw [splitBasis_symm_apply_lt _ _ _ (by simp [Fin.val_castAdd]; omega),
      splitBasis_symm_apply_lt _ _ _ hi]
    congr 1
  · have hi2 : i.val < m + 1 := i.isLt
    rw [splitBasis_symm_apply_ge u ((splitBasis 1 1).symm (c₀, c₁)) _
        (by simp only [Fin.val_castAdd]; omega),
      splitBasis_symm_apply_ge u c₀ _ (by omega)]
    have h0 : (⟨(Fin.castAdd 1 i).val - m, by simp only [Fin.val_castAdd]; omega⟩ : Fin 2) = 0 :=
      Fin.ext (by simp only [Fin.val_castAdd]; omega)
    have h1 : (⟨i.val - m, by omega⟩ : Fin 1) = 0 := Fin.ext (by omega)
    rw [h0, h1, split11_symm_0]

private theorem cap_bend_split_snd {m : ℕ} (u : QubitBasis m) (c₀ c₁ : QubitBasis 1) :
    (splitBasis (m + 1) 1 ((splitBasis m 2).symm (u, (splitBasis 1 1).symm (c₀, c₁)))).2 = c₁ := by
  funext i; fin_cases i; dsimp only
  rw [splitBasis_apply_snd, splitBasis_symm_apply_ge _ _ _ (by simp [Fin.val_natAdd])]
  have h1 : (⟨(Fin.natAdd (m + 1) (0 : Fin 1)).val - m, by simp [Fin.val_natAdd]⟩ : Fin 2) = 1 :=
    Fin.ext (by simp)
  exact (congr_arg ((splitBasis 1 1).symm (c₀, c₁)) h1).trans (split11_symm_1 c₀ c₁)

private theorem cup_bend_split_0 {n : ℕ} (u0 a : QubitBasis 1) (c : QubitBasis n) :
    (splitBasis 2 n ((castBasis (by omega : 2 + n = 1 + (n + 1))).symm
      ((splitBasis 1 (n + 1)).symm (u0,
        castBasis (by omega : 1 + n = n + 1) ((splitBasis 1 n).symm (a, c)))))).1 0 = u0 0 := by
  simp only [splitBasis_apply_fst, castBasis_symm_apply]
  have hlt : ((finCongr (by omega : 2 + n = 1 + (n + 1))) (Fin.castAdd n (0 : Fin 2))).val < 1 :=
    by simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd]; omega
  rw [splitBasis_symm_apply_lt _ _ _ hlt]; rfl

private theorem cup_bend_split_1 {n : ℕ} (u0 a : QubitBasis 1) (c : QubitBasis n) :
    (splitBasis 2 n ((castBasis (by omega : 2 + n = 1 + (n + 1))).symm
      ((splitBasis 1 (n + 1)).symm (u0,
        castBasis (by omega : 1 + n = n + 1) ((splitBasis 1 n).symm (a, c)))))).1 1 = a 0 := by
  simp only [splitBasis_apply_fst, castBasis_symm_apply]
  have hge : 1 ≤ ((finCongr (by omega : 2 + n = 1 + (n + 1))) (Fin.castAdd n (1 : Fin 2))).val :=
    by simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd]; omega
  rw [splitBasis_symm_apply_ge _ _ _ hge, castBasis_apply]
  have hlt2 : (finCongr (by omega : n + 1 = 1 + n)
      ⟨((finCongr (by omega : 2 + n = 1 + (n + 1))) (Fin.castAdd n (1 : Fin 2))).val - 1,
        by simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd]; omega⟩).val < 1 := by
    simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd]; omega
  rw [splitBasis_symm_apply_lt _ _ _ hlt2]; rfl

private theorem cup_bend_split_2 {n : ℕ} (u0 a : QubitBasis 1) (c : QubitBasis n) :
    (splitBasis 2 n ((castBasis (by omega : 2 + n = 1 + (n + 1))).symm
      ((splitBasis 1 (n + 1)).symm (u0,
        castBasis (by omega : 1 + n = n + 1) ((splitBasis 1 n).symm (a, c)))))).2 = c := by
  funext i
  simp only [splitBasis_apply_snd, castBasis_symm_apply]
  have hge : 1 ≤ ((finCongr (by omega : 2 + n = 1 + (n + 1))) (Fin.natAdd 2 i)).val := by
    simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega
  rw [splitBasis_symm_apply_ge _ _ _ hge, castBasis_apply]
  have hi : i.val < n := i.isLt
  have hge2 : 1 ≤ (finCongr (by omega : n + 1 = 1 + n)
      ⟨((finCongr (by omega : 2 + n = 1 + (n + 1))) (Fin.natAdd 2 i)).val - 1,
        by simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega⟩).val := by
    simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega
  rw [splitBasis_symm_apply_ge _ _ _ hge2]
  congr 1; ext; simp

private theorem fuse_split_fst {m₁ n₂ : ℕ} (a₁ : QubitBasis m₁) (b : QubitBasis 1)
    (z₂ : QubitBasis n₂) :
    (splitBasis m₁ (1 + n₂) ((castBasis (by omega : m₁ + (1 + n₂) = (m₁ + 1) + n₂)).symm
      ((splitBasis (m₁ + 1) n₂).symm ((splitBasis m₁ 1).symm (a₁, b), z₂)))).1 = a₁ := by
  funext i
  simp only [splitBasis_apply_fst, castBasis_symm_apply]
  have h1 : ((finCongr (by omega : m₁ + (1 + n₂) = (m₁ + 1) + n₂))
      (Fin.castAdd (1 + n₂) i)).val < m₁ + 1 := by
    simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd]; omega
  rw [splitBasis_symm_apply_lt _ _ _ h1]
  have h2 : (⟨((finCongr (by omega : m₁ + (1 + n₂) = (m₁ + 1) + n₂))
      (Fin.castAdd (1 + n₂) i)).val, h1⟩ : Fin (m₁ + 1)).val < m₁ := by
    simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd]; omega
  rw [splitBasis_symm_apply_lt _ _ _ h2]
  rfl

private theorem fuse_split_snd {m₁ n₂ : ℕ} (a₁ : QubitBasis m₁) (b : QubitBasis 1)
    (z₂ : QubitBasis n₂) :
    (splitBasis m₁ (1 + n₂) ((castBasis (by omega : m₁ + (1 + n₂) = (m₁ + 1) + n₂)).symm
      ((splitBasis (m₁ + 1) n₂).symm ((splitBasis m₁ 1).symm (a₁, b), z₂)))).2 =
      (splitBasis 1 n₂).symm (b, z₂) := by
  funext i
  simp only [splitBasis_apply_snd, castBasis_symm_apply]
  by_cases hi : i.val < 1
  · have h1 : ((finCongr (by omega : m₁ + (1 + n₂) = (m₁ + 1) + n₂))
        (Fin.natAdd m₁ i)).val < m₁ + 1 := by
      simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega
    rw [splitBasis_symm_apply_lt _ _ _ h1]
    have h2 : m₁ ≤ (⟨((finCongr (by omega : m₁ + (1 + n₂) = (m₁ + 1) + n₂))
        (Fin.natAdd m₁ i)).val, h1⟩ : Fin (m₁ + 1)).val := by
      simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega
    rw [splitBasis_symm_apply_ge _ _ _ h2, splitBasis_symm_apply_lt _ _ _ hi]
    congr 1; ext; simp
  · have h1 : m₁ + 1 ≤ ((finCongr (by omega : m₁ + (1 + n₂) = (m₁ + 1) + n₂))
        (Fin.natAdd m₁ i)).val := by
      simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega
    rw [splitBasis_symm_apply_ge _ _ _ h1, splitBasis_symm_apply_ge _ _ _ (by omega)]
    congr 1; ext; simp; omega

private theorem interp_rSpider_21_zero :
    (rSpider 2 1 Prob.zero).interp = detMatNNReal (fun z _ ↦ z 0 + z 1) := by
  ext u z
  simp only [interp_rSpider, rSpiderMatNNReal_apply, pow_one,
    div_self (by norm_num : (2 : ℝ≥0) ≠ 0), one_mul, parityZMod_one, Prob.compl_zero,
    Prob.one_val, Prob.zero_val, detMatNNReal_apply]
  have hpar : parityZMod z = z 0 + z 1 := by
    have h := parityZMod_splitBasis (n := 1) (m := 1) z
    rw [parityZMod_one, parityZMod_one, splitBasis_apply_fst, splitBasis_apply_snd] at h
    exact h
  rw [hpar]
  have hiff : u 0 + (z 0 + z 1) = 0 ↔ u = (fun _ ↦ z 0 + z 1) := by
    rw [zmod2_parity_sum]
    exact ⟨fun h ↦ by funext i; fin_cases i; exact h, fun h ↦ congr_fun h 0⟩
  by_cases h : u = (fun _ ↦ z 0 + z 1)
  · rw [hiff.mpr h, h]; simp
  · have hne : u 0 + (z 0 + z 1) ≠ 0 := fun hx ↦ h (hiff.mp hx)
    simp [h, hne]

private theorem interp_gSpider_12_one :
    (gSpider 1 2 1).interp = detMatNNReal (fun z _ ↦ z 0) := by
  ext u z
  simp only [interp_gSpider, gSpiderMatNNReal_apply, pow_one,
    div_self (by norm_num : (2 : ℝ≥0) ≠ 0), one_mul, detMatNNReal_apply]
  have h01 : (0 : QubitBasis 1) ≠ (fun _ ↦ 1) := fun h ↦ zero_ne_one (congr_fun h 0)
  rcases zmod2_eq_zero_or_one (z 0) with hz | hz
  · have hz0 : z = 0 := by funext i; fin_cases i; exact hz
    have hfun : (fun _ : Fin 2 ↦ (0 : ZMod 2)) = 0 := rfl
    simp [hz0, hfun, h01]
  · have hz1 : z = (fun _ ↦ 1) := by funext i; fin_cases i; exact hz
    simp [hz1, h01.symm]

private theorem interp_rSpider_01_ofBit (b : ZMod 2) :
    (rSpider 0 1 (Prob.ofBit b)).interp = detMatNNReal (fun _ _ ↦ b) := by
  ext u z
  simp only [interp_rSpider, rSpiderMatNNReal_apply, pow_one,
    div_self (by norm_num : (2 : ℝ≥0) ≠ 0), one_mul, parityZMod_one, parityZMod_zero_dim,
    add_zero, detMatNNReal_apply]
  have hiff : u 0 = b ↔ u = (fun _ ↦ b) :=
    ⟨fun h ↦ by funext i; fin_cases i; exact h, fun h ↦ congr_fun h 0⟩
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp only [Prob.ofBit_zero, Prob.compl_zero, Prob.one_val, Prob.zero_val]
    by_cases h : u = (fun _ ↦ 0)
    · rw [hiff.mpr h, h]; simp
    · have hne : u 0 ≠ 0 := fun hx ↦ h (hiff.mp hx)
      simp [h, hne]
  · simp only [Prob.ofBit_one, Prob.compl_one, Prob.zero_val, Prob.one_val]
    by_cases h : u = (fun _ ↦ 1)
    · rw [hiff.mpr h, h]; simp
    · have hne : u 0 = 0 :=
        (zmod2_eq_zero_or_one (u 0)).resolve_right (fun hx ↦ h (hiff.mp hx))
      simp [h, hne]

private theorem interp_ruleLLHS {n : ℕ} (lam : ℝ≥0) (mu : Fin n → ℝ≥0)
    (u : QubitBasis 0) (z : QubitBasis n) :
    (ruleLLHS n lam mu).interp u z = ruleLVec lam mu z := by
  rw [ruleLLHS_eq_seq]
  set ones : Matrix (Fin n) (Fin 1) (ZMod 2) := Matrix.of fun _ _ ↦ 1
  have hones0 : ones.mulVec 0 = 0 := by funext i; simp [ones, Matrix.mulVec, dotProduct]
  have hones1 : ones.mulVec (fun _ ↦ 1) = (fun _ ↦ 1) := by
    funext i; simp [ones, Matrix.mulVec, dotProduct]
  have hscale : ∀ (b : QubitBasis 1) (c : QubitBasis 0),
      (scaleDiag 2 (gSpider 0 1 lam)).interp b c =
        (if b = 0 then 1 else 0) + (if b = (fun _ ↦ 1) then lam else 0) := by
    intro b c
    have hc0 : c = 0 := funext fun i ↦ Fin.elim0 i
    have hc1 : (0 : QubitBasis 0) = (fun _ ↦ 1) := funext fun i ↦ Fin.elim0 i
    simp only [interp_scaleDiag, Matrix.smul_apply, smul_eq_mul, interp_gSpider,
      gSpiderMatNNReal_apply, pow_zero]
    rw [← mul_assoc, mul_div_cancel₀ _ (by norm_num : (2 : ℝ≥0) ≠ 0), one_mul]
    simp only [hc0, eq_true hc1, and_true]
  have hcol : ∀ (w₂ : QubitBasis n) (c : QubitBasis 0),
      (seq (scaleDiag 2 (gSpider 0 1 lam)) (matArrow ones)).interp w₂ c =
        (if w₂ = 0 then 1 else 0) + (if w₂ = (fun _ ↦ 1) then lam else 0) := by
    intro w₂ c
    simp only [interp_seq, interp_matArrow, Matrix.mul_apply, detMatNNReal_apply]
    rw [sum_qubitBasis_one]
    simp only [hones0, hones1, hscale]
    have h01 : (0 : QubitBasis 1) ≠ (fun _ ↦ 1) := fun h ↦ zero_ne_one (congr_fun h 0)
    simp only [↓reduceIte, h01, h01.symm, add_zero, zero_add, mul_one]
    split_ifs <;> simp
  rw [interp_seq, interp_seq, interp_rXor, Matrix.mul_apply]
  simp_rw [mul_detMatNNReal, interp_gEffects]
  simp only [interp_castDiag, interp_par, interp_idDiag, castMat_apply, tensorMat_apply,
    Matrix.one_apply, castBasis_symm_rfl_apply, splitBasis_zero_right_fst_raw]
  have hsum := Equiv.sum_comp (M := ℝ≥0) (splitBasis n n).symm
    (fun w : QubitBasis (n + n) ↦
      (∏ i : Fin n, mu i ^ (((splitBasis n n w).1 + (splitBasis n n w).2) i).val) *
        ((if (splitBasis n n w).1 = z then 1 else 0) *
          (seq (scaleDiag 2 (gSpider 0 1 lam)) (matArrow ones)).interp (splitBasis n n w).2
            (splitBasis n 0 z).2))
  rw [← hsum, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, hcol]
  rw [Finset.sum_eq_single z]
  · simp only [↓reduceIte, one_mul, mul_add, Finset.sum_add_distrib]
    have hsum0 : (∑ b : QubitBasis n,
        (∏ i : Fin n, mu i ^ ((z + b) i).val) * (if b = 0 then (1 : ℝ≥0) else 0)) =
        ∏ i : Fin n, mu i ^ (z i).val := by
      rw [Finset.sum_eq_single (0 : QubitBasis n)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsum1 : (∑ b : QubitBasis n,
        (∏ i : Fin n, mu i ^ ((z + b) i).val) * (if b = (fun _ ↦ 1) then lam else 0)) =
        lam * ∏ i : Fin n, mu i ^ (1 - (z i).val) := by
      rw [Finset.sum_eq_single (fun _ ↦ (1 : ZMod 2))]
      · simp only [↓reduceIte, Pi.add_apply, mul_comm _ lam]
        congr 1; apply Finset.prod_congr rfl; intro i _; rw [zmod2_add_one_val]
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum0, hsum1]; rfl
  · intro a _ ha; simp [ha]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem interp_ruleLRHS {n : ℕ} {lam : ℝ≥0} {mu : Fin n → ℝ≥0}
    (hmu : ∀ i, 0 < mu i) (u : QubitBasis 0) (z : QubitBasis n) :
    (ruleLRHS n lam mu).interp u z = ruleLVec lam mu z := by
  simp only [ruleLRHS_eq_scaleDiag, interp_scaleDiag, Matrix.smul_apply, smul_eq_mul, interp_seq,
    interp_matArrow, mul_detMatNNReal, interp_gEffects, subsetMat_transpose_mulVec,
    fourierParamNNReal_apply]
  have hs : 1 + lam * ∏ i : Fin n, mu i = ruleLVec lam mu 0 := (ruleLVec_zero lam mu).symm
  rw [hs]
  have hprod : (∏ j : Fin (2 ^ n - 1),
      fourierParam (ruleLVec lam mu) (nonzeroBasisEquiv n j).1 ^
        (bitDot z (nonzeroBasisEquiv n j).1).val) =
      ∏ y : QubitBasis n, fourierParam (ruleLVec lam mu) y ^ (bitDot z y).val := by
    rw [Equiv.prod_comp (nonzeroBasisEquiv n)
      (fun y : { x : QubitBasis n // x ≠ 0 } ↦
        fourierParam (ruleLVec lam mu) y.1 ^ (bitDot z y.1).val)]
    have h2 : (∏ y : { x : QubitBasis n // x ≠ 0 },
        fourierParam (ruleLVec lam mu) y.1 ^ (bitDot z y.1).val) =
        ∏ y ∈ Finset.univ.erase (0 : QubitBasis n),
          fourierParam (ruleLVec lam mu) y ^ (bitDot z y).val := by
      exact (Finset.prod_subtype (Finset.univ.erase (0 : QubitBasis n)) (fun x ↦ by simp)
        (fun y ↦ fourierParam (ruleLVec lam mu) y ^ (bitDot z y).val)).symm
    rw [h2]
    have h0 : fourierParam (ruleLVec lam mu) 0 ^ (bitDot z 0).val = 1 := by
      simp [bitDot_zero_right]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : QubitBasis n)), h0, one_mul]
  rw [hprod]
  exact fourier_mul_inversion (ruleLVec_pos hmu) z

/-! ### Soundness of spider bending and fusion rules -/

private theorem sound_gSpider_cap_bend (n m : ℕ) (μ : ℝ≥0) :
    (seq (castDiag rfl (by omega : (m + 1) + 1 = m + 2) (par (gSpider n (m + 1) μ) wire))
      (castDiag rfl (by omega : m + 0 = m) (par (idDiag m) cap))).interp =
      (gSpider (n + 1) m μ).interp := by
  ext u z
  simp only [interp_seq, interp_castDiag, interp_par, interp_gSpider, interp_idDiag, interp_cap,
    interp_wire, Matrix.mul_apply, castMat_apply, tensorMat_apply, gSpiderMatNNReal_apply,
    capMatNNReal_apply, Matrix.one_apply, castBasis_symm_rfl_apply, splitBasis_zero_right_fst_raw]
  have hsum := Equiv.sum_comp (M := ℝ≥0) (splitBasis m 2).symm
    (fun w : QubitBasis (m + 2) ↦
      ((if u = (splitBasis m 2 w).1 then (1 : ℝ≥0) else 0) *
        if (splitBasis m 2 w).2 0 = (splitBasis m 2 w).2 1 then 2 else 0) *
      (((2 : ℝ≥0) ^ n / 2 *
          ((if (splitBasis (m + 1) 1 w).1 = 0 ∧ (splitBasis n 1 z).1 = 0 then 1 else 0) +
            if (splitBasis (m + 1) 1 w).1 = (fun _ ↦ 1) ∧
                (splitBasis n 1 z).1 = (fun _ ↦ 1) then μ else 0)) *
        if (splitBasis (m + 1) 1 w).2 = (splitBasis n 1 z).2 then 1 else 0))
  rw [← hsum, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single u]
  · simp only [↓reduceIte, one_mul]
    set b : QubitBasis 1 := (splitBasis n 1 z).2
    have hsum2 := Equiv.sum_comp (M := ℝ≥0) (splitBasis 1 1).symm
      (fun c : QubitBasis 2 ↦
        (if c 0 = c 1 then (2 : ℝ≥0) else 0) *
          (((2 : ℝ≥0) ^ n / 2 *
              ((if (splitBasis (m + 1) 1 ((splitBasis m 2).symm (u, c))).1 = 0 ∧
                  (splitBasis n 1 z).1 = 0 then 1 else 0) +
                if (splitBasis (m + 1) 1 ((splitBasis m 2).symm (u, c))).1 = (fun _ ↦ 1) ∧
                  (splitBasis n 1 z).1 = (fun _ ↦ 1) then μ else 0)) *
            if (splitBasis (m + 1) 1 ((splitBasis m 2).symm (u, c))).2 = b then 1 else 0))
    rw [← hsum2, Fintype.sum_prod_type]
    simp_rw [cap_bend_split_fst, cap_bend_split_snd]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single b]
      · simp only [split11_symm_0, split11_symm_1, ↓reduceIte, mul_one,
          splitBasis_symm_eq_zero_iff, splitBasis_symm_eq_one_iff]
        have hz0 : ((splitBasis n 1 z).1 = 0 ∧ b = 0) ↔ z = 0 := by
          rw [← splitBasis_symm_eq_zero_iff, Equiv.symm_apply_apply]
        have hz1 : ((splitBasis n 1 z).1 = (fun _ ↦ 1) ∧ b = (fun _ ↦ 1)) ↔ z = (fun _ ↦ 1) := by
          rw [← splitBasis_symm_eq_one_iff, Equiv.symm_apply_apply]
        have h0 : ((u = 0 ∧ b = 0) ∧ (splitBasis n 1 z).1 = 0) ↔ (u = 0 ∧ z = 0) := by
          rw [← hz0]; tauto
        have h1 : ((u = (fun _ ↦ 1) ∧ b = (fun _ ↦ 1)) ∧ (splitBasis n 1 z).1 = (fun _ ↦ 1)) ↔
            (u = (fun _ ↦ 1) ∧ z = (fun _ ↦ 1)) := by
          rw [← hz1]; tauto
        simp only [h0, h1]
        rw [← mul_assoc, pow_succ, mul_comm ((2 : ℝ≥0) ^ n) 2, mul_div_assoc]
      · intro c₁ _ hc₁; simp [hc₁]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro c₀ _ hc₀
      rw [Finset.sum_eq_single b]
      · have hne : c₀ 0 ≠ b 0 := fun h ↦ hc₀ (by funext i; fin_cases i; exact h)
        simp [split11_symm_0, split11_symm_1, hne]
      · intro c₁ _ hc₁; simp [hc₁]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a _ ha; simp [ha.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem sound_gSpider_cup_bend (n m : ℕ) (μ : ℝ≥0) :
    (seq (castDiag (by omega : 0 + n = n) (by omega : 2 + n = 1 + (n + 1)) (par cup (idDiag n)))
      (castDiag rfl (by omega : 1 + m = m + 1) (par wire (gSpider (n + 1) m μ)))).interp =
      (gSpider n (m + 1) μ).interp := by
  ext u z
  simp only [interp_seq, interp_castDiag, interp_par, interp_gSpider, interp_idDiag, interp_cup,
    interp_wire, Matrix.mul_apply, castMat_apply, tensorMat_apply, gSpiderMatNNReal_apply,
    cupMatNNReal_apply, Matrix.one_apply, castBasis_symm_rfl_apply, splitBasis_zero_left_snd]
  have hsum := Equiv.sum_comp (M := ℝ≥0) (splitBasis 1 (n + 1)).symm
    (fun w : QubitBasis (1 + (n + 1)) ↦
      ((if (splitBasis 1 m ((castBasis (by omega : 1 + m = m + 1)).symm u)).1 =
            (splitBasis 1 (n + 1) w).1 then (1 : ℝ≥0) else 0) *
        ((2 : ℝ≥0) ^ (n + 1) / 2 *
          ((if (splitBasis 1 m ((castBasis (by omega : 1 + m = m + 1)).symm u)).2 = 0 ∧
                (splitBasis 1 (n + 1) w).2 = 0 then 1 else 0) +
            if (splitBasis 1 m ((castBasis (by omega : 1 + m = m + 1)).symm u)).2 = (fun _ ↦ 1) ∧
                (splitBasis 1 (n + 1) w).2 = (fun _ ↦ 1) then μ else 0))) *
      ((if (splitBasis 2 n ((castBasis (by omega : 2 + n = 1 + (n + 1))).symm w)).1 0 =
            (splitBasis 2 n ((castBasis (by omega : 2 + n = 1 + (n + 1))).symm w)).1 1 then
          (2 : ℝ≥0)⁻¹ else 0) *
        if (splitBasis 2 n ((castBasis (by omega : 2 + n = 1 + (n + 1))).symm w)).2 = z
          then 1 else 0))
  rw [← hsum, Fintype.sum_prod_type]
  set u0 : QubitBasis 1 := (splitBasis 1 m ((castBasis (by omega : 1 + m = m + 1)).symm u)).1
  set u' : QubitBasis m := (splitBasis 1 m ((castBasis (by omega : 1 + m = m + 1)).symm u)).2
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single u0]
  · simp only [↓reduceIte, one_mul]
    have hsum2 := Equiv.sum_comp (M := ℝ≥0)
      ((splitBasis 1 n).symm.trans (castBasis (by omega : 1 + n = n + 1)))
      (fun b : QubitBasis (n + 1) ↦
        ((2 : ℝ≥0) ^ (n + 1) / 2 *
            ((if u' = 0 ∧ b = 0 then 1 else 0) +
              if u' = (fun _ ↦ 1) ∧ b = (fun _ ↦ 1) then μ else 0)) *
          ((if (splitBasis 2 n ((castBasis (by omega : 2 + n = 1 + (n + 1))).symm
                ((splitBasis 1 (n + 1)).symm (u0, b)))).1 0 =
              (splitBasis 2 n ((castBasis (by omega : 2 + n = 1 + (n + 1))).symm
                ((splitBasis 1 (n + 1)).symm (u0, b)))).1 1 then (2 : ℝ≥0)⁻¹ else 0) *
            if (splitBasis 2 n ((castBasis (by omega : 2 + n = 1 + (n + 1))).symm
                ((splitBasis 1 (n + 1)).symm (u0, b)))).2 = z then 1 else 0))
    rw [← hsum2, Fintype.sum_prod_type]
    simp only [Equiv.trans_apply, cup_bend_split_0, cup_bend_split_1, cup_bend_split_2]
    rw [Finset.sum_eq_single u0]
    · rw [Finset.sum_eq_single z]
      · simp only [↓reduceIte, mul_one]
        have hcast0 : ∀ {a b : ℕ} (h : a = b) (v : QubitBasis a),
            castBasis h v = 0 ↔ v = 0 := by intro a b h v; subst h; rw [castBasis_rfl]; rfl
        have hcast1 : ∀ {a b : ℕ} (h : a = b) (v : QubitBasis a),
            castBasis h v = (fun _ ↦ 1) ↔ v = (fun _ ↦ 1) := by
          intro a b h v; subst h; rw [castBasis_rfl]; rfl
        have hu0_iff : (u0 = 0 ∧ u' = 0) ↔ u = 0 := by
          rw [← splitBasis_symm_eq_zero_iff, Equiv.symm_apply_apply]
          have h := hcast0 (by omega : 1 + m = m + 1)
            ((castBasis (by omega : 1 + m = m + 1)).symm u)
          rw [Equiv.apply_symm_apply] at h; exact h.symm
        have hu1_iff : (u0 = (fun _ ↦ 1) ∧ u' = (fun _ ↦ 1)) ↔ u = (fun _ ↦ 1) := by
          rw [← splitBasis_symm_eq_one_iff, Equiv.symm_apply_apply]
          have h := hcast1 (by omega : 1 + m = m + 1)
            ((castBasis (by omega : 1 + m = m + 1)).symm u)
          rw [Equiv.apply_symm_apply] at h; exact h.symm
        have h0 : (u' = 0 ∧ castBasis (by omega : 1 + n = n + 1)
            ((splitBasis 1 n).symm (u0, z)) = 0) ↔ (u = 0 ∧ z = 0) := by
          simp only [hcast0, splitBasis_symm_eq_zero_iff, ← hu0_iff]
          tauto
        have h1 : (u' = (fun _ ↦ 1) ∧ castBasis (by omega : 1 + n = n + 1)
            ((splitBasis 1 n).symm (u0, z)) = (fun _ ↦ 1)) ↔
            (u = (fun _ ↦ 1) ∧ z = (fun _ ↦ 1)) := by
          simp only [hcast1, splitBasis_symm_eq_one_iff, ← hu1_iff]
          tauto
        simp only [h0, h1]
        rw [mul_comm _ (2 : ℝ≥0)⁻¹, ← mul_assoc, pow_succ, mul_div_cancel_right₀ _ (by norm_num),
          ← div_eq_inv_mul]
      · intro c _ hc; simp [hc]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ ha
      rw [Finset.sum_eq_single z]
      · have hne : u0 0 ≠ a 0 := fun h ↦ ha (by funext i; fin_cases i; exact h.symm)
        simp [hne]
      · intro c _ hc; simp [hc]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a _ ha; simp [ha.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem sound_rSpider_cap_bend (n m : ℕ) (p : Prob) :
    (seq (castDiag rfl (by omega : (m + 1) + 1 = m + 2) (par (rSpider n (m + 1) p) wire))
      (castDiag rfl (by omega : m + 0 = m) (par (idDiag m) cap))).interp =
      (rSpider (n + 1) m p).interp := by
  ext u z
  simp only [interp_seq, interp_castDiag, interp_par, interp_rSpider, interp_idDiag, interp_cap,
    interp_wire, Matrix.mul_apply, castMat_apply, tensorMat_apply, rSpiderMatNNReal_apply,
    capMatNNReal_apply, Matrix.one_apply, castBasis_symm_rfl_apply, splitBasis_zero_right_fst_raw]
  have hsum := Equiv.sum_comp (M := ℝ≥0) (splitBasis m 2).symm
    (fun w : QubitBasis (m + 2) ↦
      ((if u = (splitBasis m 2 w).1 then (1 : ℝ≥0) else 0) *
        if (splitBasis m 2 w).2 0 = (splitBasis m 2 w).2 1 then 2 else 0) *
      (((2 : ℝ≥0) / (2 : ℝ≥0) ^ (m + 1) *
          if parityZMod (splitBasis (m + 1) 1 w).1 + parityZMod (splitBasis n 1 z).1 = 0
            then p.compl.val else p.val) *
        if (splitBasis (m + 1) 1 w).2 = (splitBasis n 1 z).2 then 1 else 0))
  rw [← hsum, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single u]
  · simp only [↓reduceIte, one_mul]
    set b : QubitBasis 1 := (splitBasis n 1 z).2
    have hsum2 := Equiv.sum_comp (M := ℝ≥0) (splitBasis 1 1).symm
      (fun c : QubitBasis 2 ↦
        (if c 0 = c 1 then (2 : ℝ≥0) else 0) *
          (((2 : ℝ≥0) / (2 : ℝ≥0) ^ (m + 1) *
              if parityZMod (splitBasis (m + 1) 1 ((splitBasis m 2).symm (u, c))).1 +
                  parityZMod (splitBasis n 1 z).1 = 0
                then p.compl.val else p.val) *
            if (splitBasis (m + 1) 1 ((splitBasis m 2).symm (u, c))).2 = b then 1 else 0))
    rw [← hsum2, Fintype.sum_prod_type]
    simp_rw [cap_bend_split_fst, cap_bend_split_snd]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single b]
      · simp only [split11_symm_0, split11_symm_1, ↓reduceIte, mul_one]
        have hpar : parityZMod ((splitBasis m 1).symm (u, b)) +
            parityZMod (splitBasis n 1 z).1 = parityZMod u + parityZMod z := by
          rw [parityZMod_splitBasis, Equiv.apply_symm_apply,
            parityZMod_splitBasis (n := n) (m := 1) z]
          dsimp only [b]; ring
        rw [hpar, ← mul_assoc, pow_succ, ← div_div, mul_div_cancel₀ _ (by norm_num)]
      · intro c₁ _ hc₁; simp [hc₁]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro c₀ _ hc₀
      rw [Finset.sum_eq_single b]
      · have hne : c₀ 0 ≠ b 0 := fun h ↦ hc₀ (by funext i; fin_cases i; exact h)
        simp [split11_symm_0, split11_symm_1, hne]
      · intro c₁ _ hc₁; simp [hc₁]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a _ ha; simp [ha.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem sound_rSpider_cup_bend (n m : ℕ) (p : Prob) :
    (seq (castDiag (by omega : 0 + n = n) (by omega : 2 + n = 1 + (n + 1)) (par cup (idDiag n)))
      (castDiag rfl (by omega : 1 + m = m + 1) (par wire (rSpider (n + 1) m p)))).interp =
      (rSpider n (m + 1) p).interp := by
  ext u z
  simp only [interp_seq, interp_castDiag, interp_par, interp_rSpider, interp_idDiag, interp_cup,
    interp_wire, Matrix.mul_apply, castMat_apply, tensorMat_apply, rSpiderMatNNReal_apply,
    cupMatNNReal_apply, Matrix.one_apply, castBasis_symm_rfl_apply, splitBasis_zero_left_snd]
  have hsum := Equiv.sum_comp (M := ℝ≥0) (splitBasis 1 (n + 1)).symm
    (fun w : QubitBasis (1 + (n + 1)) ↦
      ((if (splitBasis 1 m ((castBasis (by omega : 1 + m = m + 1)).symm u)).1 =
            (splitBasis 1 (n + 1) w).1 then (1 : ℝ≥0) else 0) *
        ((2 : ℝ≥0) / (2 : ℝ≥0) ^ m *
          if parityZMod (splitBasis 1 m ((castBasis (by omega : 1 + m = m + 1)).symm u)).2 +
              parityZMod (splitBasis 1 (n + 1) w).2 = 0
            then p.compl.val else p.val)) *
      ((if (splitBasis 2 n ((castBasis (by omega : 2 + n = 1 + (n + 1))).symm w)).1 0 =
            (splitBasis 2 n ((castBasis (by omega : 2 + n = 1 + (n + 1))).symm w)).1 1 then
          (2 : ℝ≥0)⁻¹ else 0) *
        if (splitBasis 2 n ((castBasis (by omega : 2 + n = 1 + (n + 1))).symm w)).2 = z
          then 1 else 0))
  rw [← hsum, Fintype.sum_prod_type]
  set u0 : QubitBasis 1 := (splitBasis 1 m ((castBasis (by omega : 1 + m = m + 1)).symm u)).1
  set u' : QubitBasis m := (splitBasis 1 m ((castBasis (by omega : 1 + m = m + 1)).symm u)).2
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single u0]
  · simp only [↓reduceIte, one_mul]
    have hsum2 := Equiv.sum_comp (M := ℝ≥0)
      ((splitBasis 1 n).symm.trans (castBasis (by omega : 1 + n = n + 1)))
      (fun b : QubitBasis (n + 1) ↦
        ((2 : ℝ≥0) / (2 : ℝ≥0) ^ m *
            if parityZMod u' + parityZMod b = 0 then p.compl.val else p.val) *
          ((if (splitBasis 2 n ((castBasis (by omega : 2 + n = 1 + (n + 1))).symm
                ((splitBasis 1 (n + 1)).symm (u0, b)))).1 0 =
              (splitBasis 2 n ((castBasis (by omega : 2 + n = 1 + (n + 1))).symm
                ((splitBasis 1 (n + 1)).symm (u0, b)))).1 1 then (2 : ℝ≥0)⁻¹ else 0) *
            if (splitBasis 2 n ((castBasis (by omega : 2 + n = 1 + (n + 1))).symm
                ((splitBasis 1 (n + 1)).symm (u0, b)))).2 = z then 1 else 0))
    rw [← hsum2, Fintype.sum_prod_type]
    simp only [Equiv.trans_apply, cup_bend_split_0, cup_bend_split_1, cup_bend_split_2]
    rw [Finset.sum_eq_single u0]
    · rw [Finset.sum_eq_single z]
      · simp only [↓reduceIte, mul_one]
        have hpar_cast : ∀ {a b : ℕ} (h : a = b) (v : QubitBasis a),
            parityZMod (castBasis h v) = parityZMod v := by
          intro a b h v; subst h; rw [castBasis_rfl]; rfl
        have hpar_u : parityZMod u = parityZMod u0 + parityZMod u' := by
          calc parityZMod u
              = parityZMod (castBasis (by omega : 1 + m = m + 1)
                  ((castBasis (by omega : 1 + m = m + 1)).symm u)) := by
                    rw [Equiv.apply_symm_apply]
            _ = parityZMod ((castBasis (by omega : 1 + m = m + 1)).symm u) := hpar_cast _ _
            _ = parityZMod u0 + parityZMod u' := parityZMod_splitBasis (n := 1) (m := m) _
        have hpar_b : parityZMod (castBasis (by omega : 1 + n = n + 1)
            ((splitBasis 1 n).symm (u0, z))) = parityZMod u0 + parityZMod z := by
          simp only [hpar_cast, parityZMod_splitBasis, Equiv.apply_symm_apply]
        simp only [hpar_b, hpar_u, show parityZMod u' + (parityZMod u0 + parityZMod z) =
            parityZMod u0 + parityZMod u' + parityZMod z by ring]
        rw [mul_comm _ (2 : ℝ≥0)⁻¹, ← mul_assoc, pow_succ, div_eq_mul_inv, div_eq_mul_inv,
          mul_inv]
        push_cast; ring
      · intro c _ hc; simp [hc]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ ha
      rw [Finset.sum_eq_single z]
      · have hne : u0 0 ≠ a 0 := fun h ↦ ha (by funext i; fin_cases i; exact h.symm)
        simp [hne]
      · intro c _ hc; simp [hc]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a _ ha; simp [ha.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem sound_f1 (n₁ m₁ n₂ m₂ : ℕ) (μ ν : ℝ≥0) :
    (seq (par (gSpider n₁ (m₁ + 1) μ) (idDiag n₂))
      (castDiag (by omega : m₁ + (1 + n₂) = (m₁ + 1) + n₂) rfl
        (par (idDiag m₁) (gSpider (1 + n₂) m₂ ν)))).interp =
      (gSpider (n₁ + n₂) (m₁ + m₂) (μ * ν)).interp := by
  ext u z
  simp only [interp_seq, interp_castDiag, interp_par, interp_gSpider, interp_idDiag,
    Matrix.mul_apply, castMat_apply, tensorMat_apply, gSpiderMatNNReal_apply, Matrix.one_apply,
    castBasis_symm_rfl_apply]
  have hsum := Equiv.sum_comp (M := ℝ≥0) (splitBasis (m₁ + 1) n₂).symm
    (fun w : QubitBasis ((m₁ + 1) + n₂) ↦
      ((if (splitBasis m₁ m₂ u).1 =
            (splitBasis m₁ (1 + n₂)
              ((castBasis (by omega : m₁ + (1 + n₂) = (m₁ + 1) + n₂)).symm w)).1
          then (1 : ℝ≥0) else 0) *
        ((2 : ℝ≥0) ^ (1 + n₂) / 2 *
          ((if (splitBasis m₁ m₂ u).2 = 0 ∧
                (splitBasis m₁ (1 + n₂)
                  ((castBasis (by omega : m₁ + (1 + n₂) = (m₁ + 1) + n₂)).symm w)).2 = 0
              then 1 else 0) +
            if (splitBasis m₁ m₂ u).2 = (fun _ ↦ 1) ∧
                (splitBasis m₁ (1 + n₂)
                  ((castBasis (by omega : m₁ + (1 + n₂) = (m₁ + 1) + n₂)).symm w)).2 =
                  (fun _ ↦ 1) then ν else 0))) *
      (((2 : ℝ≥0) ^ n₁ / 2 *
          ((if (splitBasis (m₁ + 1) n₂ w).1 = 0 ∧ (splitBasis n₁ n₂ z).1 = 0 then 1 else 0) +
            if (splitBasis (m₁ + 1) n₂ w).1 = (fun _ ↦ 1) ∧ (splitBasis n₁ n₂ z).1 = (fun _ ↦ 1)
              then μ else 0)) *
        if (splitBasis (m₁ + 1) n₂ w).2 = (splitBasis n₁ n₂ z).2 then 1 else 0))
  rw [← hsum, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single (splitBasis n₁ n₂ z).2]
  · simp only [↓reduceIte, mul_one]
    have hsum2 := Equiv.sum_comp (M := ℝ≥0) (splitBasis m₁ 1).symm
      (fun a : QubitBasis (m₁ + 1) ↦
        ((if (splitBasis m₁ m₂ u).1 =
              (splitBasis m₁ (1 + n₂) ((castBasis (by omega : m₁ + (1 + n₂) = (m₁ + 1) + n₂)).symm
                ((splitBasis (m₁ + 1) n₂).symm (a, (splitBasis n₁ n₂ z).2)))).1
            then (1 : ℝ≥0) else 0) *
          ((2 : ℝ≥0) ^ (1 + n₂) / 2 *
            ((if (splitBasis m₁ m₂ u).2 = 0 ∧
                  (splitBasis m₁ (1 + n₂)
                    ((castBasis (by omega : m₁ + (1 + n₂) = (m₁ + 1) + n₂)).symm
                      ((splitBasis (m₁ + 1) n₂).symm (a, (splitBasis n₁ n₂ z).2)))).2 = 0
                then 1 else 0) +
              if (splitBasis m₁ m₂ u).2 = (fun _ ↦ 1) ∧
                  (splitBasis m₁ (1 + n₂)
                    ((castBasis (by omega : m₁ + (1 + n₂) = (m₁ + 1) + n₂)).symm
                      ((splitBasis (m₁ + 1) n₂).symm (a, (splitBasis n₁ n₂ z).2)))).2 = (fun _ ↦ 1)
                then ν else 0))) *
        ((2 : ℝ≥0) ^ n₁ / 2 *
          ((if a = 0 ∧ (splitBasis n₁ n₂ z).1 = 0 then 1 else 0) +
            if a = (fun _ ↦ 1) ∧ (splitBasis n₁ n₂ z).1 = (fun _ ↦ 1) then μ else 0)))
    rw [← hsum2, Fintype.sum_prod_type]
    simp_rw [fuse_split_fst, fuse_split_snd]
    rw [Finset.sum_eq_single (splitBasis m₁ m₂ u).1]
    · simp only [↓reduceIte, one_mul]
      rw [sum_qubitBasis_one]
      have h01 : (0 : QubitBasis 1) ≠ (fun _ ↦ 1) := fun h ↦ zero_ne_one (congr_fun h 0)
      have hu0 : ((splitBasis m₁ m₂ u).1 = 0 ∧ (splitBasis m₁ m₂ u).2 = 0) ↔ u = 0 := by
        rw [← splitBasis_symm_eq_zero_iff, Equiv.symm_apply_apply]
      have hu1 : ((splitBasis m₁ m₂ u).1 = (fun _ ↦ 1) ∧ (splitBasis m₁ m₂ u).2 = (fun _ ↦ 1)) ↔
          u = (fun _ ↦ 1) := by
        rw [← splitBasis_symm_eq_one_iff, Equiv.symm_apply_apply]
      have hz0 : ((splitBasis n₁ n₂ z).1 = 0 ∧ (splitBasis n₁ n₂ z).2 = 0) ↔ z = 0 := by
        rw [← splitBasis_symm_eq_zero_iff, Equiv.symm_apply_apply]
      have hz1 : ((splitBasis n₁ n₂ z).1 = (fun _ ↦ 1) ∧ (splitBasis n₁ n₂ z).2 = (fun _ ↦ 1)) ↔
          z = (fun _ ↦ 1) := by
        rw [← splitBasis_symm_eq_one_iff, Equiv.symm_apply_apply]
      simp only [splitBasis_symm_eq_zero_iff, splitBasis_symm_eq_one_iff, eq_false h01,
        eq_false h01.symm, true_and, and_true, false_and, and_false, ↓reduceIte, add_zero, zero_add]
      have hfact : ∀ a b c d : ℝ≥0,
          (((2 : ℝ≥0) ^ (1 + n₂) / 2) * a) * (((2 : ℝ≥0) ^ n₁ / 2) * b) +
          (((2 : ℝ≥0) ^ (1 + n₂) / 2) * c) * (((2 : ℝ≥0) ^ n₁ / 2) * d) =
          ((2 : ℝ≥0) ^ (n₁ + n₂) / 2) * (a * b + c * d) := by
        intro a b c d; rw [← two_pow_half_mul n₁ n₂]; ring
      rw [hfact]
      apply congrArg (fun x : ℝ≥0 ↦ (x : ℝ))
      apply congrArg (fun x : ℝ≥0 ↦ ((2 : ℝ≥0) ^ (n₁ + n₂) / 2) * x)
      apply congrArg₂ (· + ·)
      · by_cases h : u = 0 ∧ z = 0
        · rcases h with ⟨hu, hz⟩
          have h12 := hu0.mpr hu; have h34 := hz0.mpr hz
          rw [h12.1, h12.2, h34.1, h34.2, hu, hz]; simp
        · simp only [h, ↓reduceIte]
          by_cases hA : (splitBasis m₁ m₂ u).2 = 0 ∧ (splitBasis n₁ n₂ z).2 = 0
          · by_cases hB : (splitBasis m₁ m₂ u).1 = 0 ∧ (splitBasis n₁ n₂ z).1 = 0
            · exact (h ⟨hu0.mp ⟨hB.1, hA.1⟩, hz0.mp ⟨hB.2, hA.2⟩⟩).elim
            · simp [hA, hB]
          · simp [hA]
      · by_cases h : u = (fun _ ↦ 1) ∧ z = (fun _ ↦ 1)
        · rcases h with ⟨hu, hz⟩
          have h12 := hu1.mpr hu; have h34 := hz1.mpr hz
          rw [h12.1, h12.2, h34.1, h34.2, hu, hz]; simp [mul_comm]
        · simp only [h, ↓reduceIte]
          by_cases hA : (splitBasis m₁ m₂ u).2 = (fun _ ↦ 1) ∧ (splitBasis n₁ n₂ z).2 = (fun _ ↦ 1)
          · by_cases hB : (splitBasis m₁ m₂ u).1 = (fun _ ↦ 1) ∧
                (splitBasis n₁ n₂ z).1 = (fun _ ↦ 1)
            · exact (h ⟨hu1.mp ⟨hB.1, hA.1⟩, hz1.mp ⟨hB.2, hA.2⟩⟩).elim
            · simp [hA, hB]
          · simp [hA]
    · intro a₁ _ ha₁; simp [ha₁.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro b _ hb; simp [hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem sound_f2 (n₁ m₁ n₂ m₂ : ℕ) (p q : Prob) :
    (seq (par (rSpider n₁ (m₁ + 1) p) (idDiag n₂))
      (castDiag (by omega : m₁ + (1 + n₂) = (m₁ + 1) + n₂) rfl
        (par (idDiag m₁) (rSpider (1 + n₂) m₂ q)))).interp =
      (rSpider (n₁ + n₂) (m₁ + m₂) (p.xor q)).interp := by
  ext u z
  simp only [interp_seq, interp_castDiag, interp_par, interp_rSpider, interp_idDiag,
    Matrix.mul_apply, castMat_apply, tensorMat_apply, rSpiderMatNNReal_apply, Matrix.one_apply,
    castBasis_symm_rfl_apply]
  have hsum := Equiv.sum_comp (M := ℝ≥0) (splitBasis (m₁ + 1) n₂).symm
    (fun w : QubitBasis ((m₁ + 1) + n₂) ↦
      ((if (splitBasis m₁ m₂ u).1 =
            (splitBasis m₁ (1 + n₂)
              ((castBasis (by omega : m₁ + (1 + n₂) = (m₁ + 1) + n₂)).symm w)).1
          then (1 : ℝ≥0) else 0) *
        ((2 : ℝ≥0) / (2 : ℝ≥0) ^ m₂ *
          if parityZMod (splitBasis m₁ m₂ u).2 +
              parityZMod (splitBasis m₁ (1 + n₂)
                ((castBasis (by omega : m₁ + (1 + n₂) = (m₁ + 1) + n₂)).symm w)).2 = 0
            then q.compl.val else q.val)) *
      (((2 : ℝ≥0) / (2 : ℝ≥0) ^ (m₁ + 1) *
          if parityZMod (splitBasis (m₁ + 1) n₂ w).1 +
              parityZMod (splitBasis n₁ n₂ z).1 = 0
            then p.compl.val else p.val) *
        if (splitBasis (m₁ + 1) n₂ w).2 = (splitBasis n₁ n₂ z).2 then 1 else 0))
  rw [← hsum, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single (splitBasis n₁ n₂ z).2]
  · simp only [↓reduceIte, mul_one]
    have hsum2 := Equiv.sum_comp (M := ℝ≥0) (splitBasis m₁ 1).symm
      (fun a : QubitBasis (m₁ + 1) ↦
        ((if (splitBasis m₁ m₂ u).1 =
              (splitBasis m₁ (1 + n₂) ((castBasis (by omega : m₁ + (1 + n₂) = (m₁ + 1) + n₂)).symm
                ((splitBasis (m₁ + 1) n₂).symm (a, (splitBasis n₁ n₂ z).2)))).1
            then (1 : ℝ≥0) else 0) *
          ((2 : ℝ≥0) / (2 : ℝ≥0) ^ m₂ *
            if parityZMod (splitBasis m₁ m₂ u).2 +
                parityZMod (splitBasis m₁ (1 + n₂)
                  ((castBasis (by omega : m₁ + (1 + n₂) = (m₁ + 1) + n₂)).symm
                    ((splitBasis (m₁ + 1) n₂).symm (a, (splitBasis n₁ n₂ z).2)))).2 = 0
              then q.compl.val else q.val)) *
        ((2 : ℝ≥0) / (2 : ℝ≥0) ^ (m₁ + 1) *
          if parityZMod a + parityZMod (splitBasis n₁ n₂ z).1 = 0
            then p.compl.val else p.val))
    rw [← hsum2, Fintype.sum_prod_type]
    simp_rw [fuse_split_fst, fuse_split_snd]
    rw [Finset.sum_eq_single (splitBasis m₁ m₂ u).1]
    · simp only [↓reduceIte, one_mul]
      rw [sum_qubitBasis_one]
      simp only [parityZMod_splitBasis, Equiv.apply_symm_apply, parityZMod_one, Pi.zero_apply]
      set s₁ : ZMod 2 := parityZMod (splitBasis m₁ m₂ u).1 + parityZMod (splitBasis n₁ n₂ z).1
      set s₂ : ZMod 2 := parityZMod (splitBasis m₁ m₂ u).2 + parityZMod (splitBasis n₁ n₂ z).2
      have hpar_tot : parityZMod (splitBasis m₁ m₂ u).1 + parityZMod (splitBasis m₁ m₂ u).2 +
          (parityZMod (splitBasis n₁ n₂ z).1 + parityZMod (splitBasis n₁ n₂ z).2) = s₁ + s₂ := by
        dsimp only [s₁, s₂]; ring
      rw [show parityZMod (splitBasis m₁ m₂ u).2 + (0 + parityZMod (splitBasis n₁ n₂ z).2) = s₂ by
          dsimp only [s₂]; ring,
        show parityZMod (splitBasis m₁ m₂ u).1 + 0 + parityZMod (splitBasis n₁ n₂ z).1 = s₁ by
          dsimp only [s₁]; ring,
        show parityZMod (splitBasis m₁ m₂ u).2 + (1 + parityZMod (splitBasis n₁ n₂ z).2) = s₂ + 1 by
          dsimp only [s₂]; ring,
        show parityZMod (splitBasis m₁ m₂ u).1 + 1 + parityZMod (splitBasis n₁ n₂ z).1 = s₁ + 1 by
          dsimp only [s₁]; ring, hpar_tot]
      have hpref : ((2 : ℝ≥0) / (2 : ℝ≥0) ^ m₂) * ((2 : ℝ≥0) / (2 : ℝ≥0) ^ (m₁ + 1)) =
          (2 : ℝ≥0) / (2 : ℝ≥0) ^ (m₁ + m₂) := by
        rw [pow_succ, pow_add, div_mul_div_comm,
          mul_comm ((2 : ℝ≥0) ^ m₂) ((2 : ℝ≥0) ^ m₁ * 2),
          mul_comm ((2 : ℝ≥0) ^ m₁) 2, mul_assoc 2 ((2 : ℝ≥0) ^ m₁),
          mul_div_mul_left _ _ (by norm_num : (2 : ℝ≥0) ≠ 0)]
      have hfact : ∀ a b c d : ℝ≥0,
          ((2 : ℝ≥0) / (2 : ℝ≥0) ^ m₂ * a) * ((2 : ℝ≥0) / (2 : ℝ≥0) ^ (m₁ + 1) * b) +
          ((2 : ℝ≥0) / (2 : ℝ≥0) ^ m₂ * c) * ((2 : ℝ≥0) / (2 : ℝ≥0) ^ (m₁ + 1) * d) =
          ((2 : ℝ≥0) / (2 : ℝ≥0) ^ (m₁ + m₂)) * (a * b + c * d) := by
        intro a b c d; rw [← hpref]; ring
      rw [hfact]
      apply congrArg (fun x : ℝ≥0 ↦ (x : ℝ))
      apply congrArg (fun x : ℝ≥0 ↦ ((2 : ℝ≥0) / (2 : ℝ≥0) ^ (m₁ + m₂)) * x)
      rcases zmod2_eq_zero_or_one s₁ with hs₁ | hs₁ <;>
        rcases zmod2_eq_zero_or_one s₂ with hs₂ | hs₂ <;>
        simp only [hs₁, hs₂, zero_add, add_zero, zmod2_one_add_one, one_ne_zero, ↓reduceIte,
          Prob.xor_val, Prob.xor_compl_val] <;> ring
    · intro a₁ _ ha₁; simp [ha₁.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro b _ hb; simp [hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Soundness theorem (`main.tex:324, 378`) -/

/-- Every derivable equality `DiagramEq D₁ D₂` in the decohered ZX-calculus is sound with
respect to direct matrix semantics `DecZX.interp` (`main.tex:324, 378`). -/
theorem DiagramEq.sound {n m : ℕ} {D₁ D₂ : DecZX n m} (h : DiagramEq D₁ D₂) :
    D₁.interp = D₂.interp := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | par_cong _ _ ih₁ ih₂ => simp only [interp_par, ih₁, ih₂]
  | seq_cong _ _ ih₁ ih₂ => simp only [interp_seq, ih₁, ih₂]
  | seq_assoc _ _ _ => simp only [interp_seq, Matrix.mul_assoc]
  | seq_id_left _ => simp only [interp_seq, interp_idDiag, Matrix.mul_one]
  | seq_id_right _ => simp only [interp_seq, interp_idDiag, Matrix.one_mul]
  | @par_assoc n₁ m₁ n₂ m₂ n₃ m₃ A B C =>
    ext u z
    simp only [interp_castDiag, interp_par, castMat_apply, tensorMat_apply, mul_assoc]
    have hA1 : (splitBasis m₁ m₂ (splitBasis (m₁ + m₂) m₃
        ((castBasis (Nat.add_assoc m₁ m₂ m₃)).symm u)).1).1 = (splitBasis m₁ (m₂ + m₃) u).1 := by
      funext i; simp only [splitBasis_apply_fst, castBasis_symm_apply]; congr 1
    have hA2 : (splitBasis n₁ n₂ (splitBasis (n₁ + n₂) n₃
        ((castBasis (Nat.add_assoc n₁ n₂ n₃)).symm z)).1).1 = (splitBasis n₁ (n₂ + n₃) z).1 := by
      funext i; simp only [splitBasis_apply_fst, castBasis_symm_apply]; congr 1
    have hB1 : (splitBasis m₁ m₂ (splitBasis (m₁ + m₂) m₃
        ((castBasis (Nat.add_assoc m₁ m₂ m₃)).symm u)).1).2 =
        (splitBasis m₂ m₃ (splitBasis m₁ (m₂ + m₃) u).2).1 := by
      funext i; simp only [splitBasis_apply_fst, splitBasis_apply_snd, castBasis_symm_apply]
      congr 1
    have hB2 : (splitBasis n₁ n₂ (splitBasis (n₁ + n₂) n₃
        ((castBasis (Nat.add_assoc n₁ n₂ n₃)).symm z)).1).2 =
        (splitBasis n₂ n₃ (splitBasis n₁ (n₂ + n₃) z).2).1 := by
      funext i; simp only [splitBasis_apply_fst, splitBasis_apply_snd, castBasis_symm_apply]
      congr 1
    have hC1 : (splitBasis (m₁ + m₂) m₃ ((castBasis (Nat.add_assoc m₁ m₂ m₃)).symm u)).2 =
        (splitBasis m₂ m₃ (splitBasis m₁ (m₂ + m₃) u).2).2 := by
      funext i; simp only [splitBasis_apply_snd, castBasis_symm_apply]
      congr 1; ext; simp; omega
    have hC2 : (splitBasis (n₁ + n₂) n₃ ((castBasis (Nat.add_assoc n₁ n₂ n₃)).symm z)).2 =
        (splitBasis n₂ n₃ (splitBasis n₁ (n₂ + n₃) z).2).2 := by
      funext i; simp only [splitBasis_apply_snd, castBasis_symm_apply]
      congr 1; ext; simp; omega
    rw [hA1, hA2, hB1, hB2, hC1, hC2]
  | par_empty_left D =>
    ext u z
    simp only [interp_castDiag, interp_par, interp_empty, castMat_apply, tensorMat_apply,
      Matrix.one_apply, splitBasis_zero_left_snd]
    have h1 : (splitBasis 0 _ ((castBasis (Nat.zero_add _)).symm u)).1 =
        (splitBasis 0 _ ((castBasis (Nat.zero_add _)).symm z)).1 := funext fun i ↦ Fin.elim0 i
    simp only [h1, ↓reduceIte, one_mul]
  | par_empty_right D =>
    ext u z
    simp only [interp_castDiag, interp_par, interp_empty, castMat_apply, tensorMat_apply,
      Matrix.one_apply, splitBasis_zero_right_fst]
    have h1 : (splitBasis _ 0 ((castBasis (Nat.add_zero _)).symm u)).2 =
        (splitBasis _ 0 ((castBasis (Nat.add_zero _)).symm z)).2 := funext fun i ↦ Fin.elim0 i
    simp only [h1, ↓reduceIte, mul_one]
  | interchange _ _ _ _ => simp only [interp_seq, interp_par, tensorMat_mul]
  | perm_id _ => simp only [interp_permDiag, interp_idDiag, permBasis_one, detMatNNReal_id]
  | perm_comp _ _ => simp only [interp_seq, interp_permDiag, detMatNNReal_mul, permBasis_mul]
  | @perm_par k l σ τ =>
    simp only [interp_par, interp_permDiag, detMatNNReal_tensor]
    apply detMatNNReal_congr
    intro z; funext i
    simp only [permBasis_apply, sumPerm_symm]
    by_cases hi : i.val < k
    · rw [splitBasis_symm_apply_lt _ _ _ hi, permBasis_apply, splitBasis_apply_fst]
      have heq : i = Fin.castAdd l ⟨i.val, hi⟩ := Fin.ext rfl
      conv_rhs => rw [heq, sumPerm_castAdd]
    · rw [splitBasis_symm_apply_ge _ _ _ (by omega), permBasis_apply, splitBasis_apply_snd]
      have heq : i = Fin.natAdd k ⟨i.val - k, by omega⟩ := Fin.ext (by simp; omega)
      conv_rhs => rw [heq, sumPerm_natAdd]
  | perm_swap =>
    simp only [interp_permDiag, interp_swap, swapMatNNReal_eq_detMat]
    apply detMatNNReal_congr; intro z; funext i; fin_cases i <;> simp [permBasis_apply]
  | perm_nat_par D₁ D₂ =>
    ext u z
    rw [interp_seq, interp_seq, interp_swapBlock, interp_swapBlock, interp_par, interp_par,
      mul_detMatNNReal]
    simp only [tensorMat_apply, Matrix.mul_apply, detMatNNReal_apply, Equiv.apply_symm_apply]
    set w0 : QubitBasis (_ + _) :=
      (splitBasis _ _).symm ((splitBasis _ _ u).2, (splitBasis _ _ u).1)
    have hiff : ∀ w, u = (splitBasis _ _).symm ((splitBasis _ _ w).2, (splitBasis _ _ w).1) ↔
        w = w0 := by
      intro w
      constructor
      · intro h; apply (splitBasis _ _).injective; rw [Equiv.apply_symm_apply]
        have hu := congr_arg (splitBasis _ _) h; rw [Equiv.apply_symm_apply] at hu
        exact Prod.ext (congr_arg Prod.snd hu).symm (congr_arg Prod.fst hu).symm
      · intro h; subst h; apply (splitBasis _ _).injective; simp [w0]
    rw [Finset.sum_eq_single w0]
    · rw [show (if u = (splitBasis _ _).symm ((splitBasis _ _ w0).2, (splitBasis _ _ w0).1)
          then (1 : ℝ≥0) else 0) = 1 from by simp [(hiff w0).mpr rfl]]
      simp only [one_mul, w0, Equiv.apply_symm_apply, mul_comm]
    · intro w _ hw
      have hne : u ≠ (splitBasis _ _).symm ((splitBasis _ _ w).2, (splitBasis _ _ w).1) :=
        fun h ↦ hw ((hiff w).mp h)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | snake_left =>
    ext u z
    simp only [interp_seq, interp_castDiag, interp_par, interp_cup, interp_cap, interp_wire,
      Matrix.mul_apply, castMat_apply, tensorMat_apply, cupMatNNReal_apply, capMatNNReal_apply,
      Matrix.one_apply, castBasis_symm_rfl_apply, splitBasis_zero_right_fst_raw,
      splitBasis_zero_one_snd]
    have hsum := Equiv.sum_comp (M := ℝ≥0) (splitBasis 1 2).symm
      (fun w : QubitBasis (1 + 2) ↦
        ((if u = (splitBasis 1 2 w).1 then (1 : ℝ≥0) else 0) *
          if (splitBasis 1 2 w).2 0 = (splitBasis 1 2 w).2 1 then 2 else 0) *
        ((if (splitBasis 2 1 w).1 0 = (splitBasis 2 1 w).1 1 then (2 : ℝ≥0)⁻¹ else 0) *
          if (splitBasis 2 1 w).2 = z then 1 else 0))
    rw [← hsum, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single u]
    · simp only [↓reduceIte, one_mul]
      have hsum2 := Equiv.sum_comp (M := ℝ≥0) (splitBasis 1 1).symm
        (fun b : QubitBasis 2 ↦
          (if b 0 = b 1 then (2 : ℝ≥0) else 0) *
            ((if (splitBasis 2 1 ((splitBasis 1 2).symm (u, b))).1 0 =
                (splitBasis 2 1 ((splitBasis 1 2).symm (u, b))).1 1 then (2 : ℝ≥0)⁻¹ else 0) *
              if (splitBasis 2 1 ((splitBasis 1 2).symm (u, b))).2 = z then 1 else 0))
      rw [← hsum2, Fintype.sum_prod_type]
      have hev : ∀ (b₀ b₁ : QubitBasis 1),
          (splitBasis 1 1).symm (b₀, b₁) 0 = b₀ 0 ∧ (splitBasis 1 1).symm (b₀, b₁) 1 = b₁ 0 ∧
          (splitBasis 2 1 ((splitBasis 1 2).symm (u, (splitBasis 1 1).symm (b₀, b₁)))).1 0 = u 0 ∧
          (splitBasis 2 1 ((splitBasis 1 2).symm (u, (splitBasis 1 1).symm (b₀, b₁)))).1 1 = b₀ 0 ∧
          (splitBasis 2 1 ((splitBasis 1 2).symm (u, (splitBasis 1 1).symm (b₀, b₁)))).2 = b₁ := by
        intro b₀ b₁
        refine ⟨split11_symm_0 _ _, split11_symm_1 _ _, ?_, ?_, ?_⟩
        · rw [splitBasis_apply_fst, splitBasis_symm_apply_lt _ _ _ (by decide)]; rfl
        · rw [splitBasis_apply_fst, splitBasis_symm_apply_ge _ _ _ (by decide)]
          exact split11_symm_0 b₀ b₁
        · funext i; fin_cases i; dsimp only
          rw [splitBasis_apply_snd, splitBasis_symm_apply_ge _ _ _ (by decide)]
          exact split11_symm_1 b₀ b₁
      simp_rw [(hev _ _).1, (hev _ _).2.1, (hev _ _).2.2.1, (hev _ _).2.2.2.1, (hev _ _).2.2.2.2]
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single z]
        · have hu_eq : u 0 = z 0 ↔ u = z :=
            ⟨fun h ↦ by funext i; fin_cases i; exact h, fun h ↦ congr_fun h 0⟩
          by_cases h : u = z
          · subst h; simp
          · have h0 : u 0 ≠ z 0 := fun hx ↦ h (hu_eq.mp hx); simp [h, h0]
        · intro b₁ _ hb₁; simp [hb₁]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro b₀ _ hb₀
        have hne : u 0 ≠ b₀ 0 := fun h ↦ hb₀ (by funext i; fin_cases i; exact h.symm)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ ha; simp [ha.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | snake_right =>
    ext u z
    simp only [interp_seq, interp_castDiag, interp_par, interp_cup, interp_cap, interp_wire,
      Matrix.mul_apply, castMat_apply, tensorMat_apply, cupMatNNReal_apply, capMatNNReal_apply,
      Matrix.one_apply, castBasis_symm_rfl_apply, splitBasis_zero_right_fst_raw,
      splitBasis_zero_one_snd]
    have hsum := Equiv.sum_comp (M := ℝ≥0) (splitBasis 1 2).symm
      (fun w : QubitBasis (1 + 2) ↦
        ((if (splitBasis 2 1 w).1 0 = (splitBasis 2 1 w).1 1 then (2 : ℝ≥0) else 0) *
          if u = (splitBasis 2 1 w).2 then 1 else 0) *
        ((if (splitBasis 1 2 w).1 = z then 1 else 0) *
          if (splitBasis 1 2 w).2 0 = (splitBasis 1 2 w).2 1 then (2 : ℝ≥0)⁻¹ else 0))
    rw [← hsum, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single z]
    · simp only [↓reduceIte, one_mul]
      have hsum2 := Equiv.sum_comp (M := ℝ≥0) (splitBasis 1 1).symm
        (fun b : QubitBasis 2 ↦
          ((if (splitBasis 2 1 ((splitBasis 1 2).symm (z, b))).1 0 =
              (splitBasis 2 1 ((splitBasis 1 2).symm (z, b))).1 1 then (2 : ℝ≥0) else 0) *
            if u = (splitBasis 2 1 ((splitBasis 1 2).symm (z, b))).2 then 1 else 0) *
          if b 0 = b 1 then (2 : ℝ≥0)⁻¹ else 0)
      rw [← hsum2, Fintype.sum_prod_type]
      have hev : ∀ (b₀ b₁ : QubitBasis 1),
          (splitBasis 1 1).symm (b₀, b₁) 0 = b₀ 0 ∧ (splitBasis 1 1).symm (b₀, b₁) 1 = b₁ 0 ∧
          (splitBasis 2 1 ((splitBasis 1 2).symm (z, (splitBasis 1 1).symm (b₀, b₁)))).1 0 = z 0 ∧
          (splitBasis 2 1 ((splitBasis 1 2).symm (z, (splitBasis 1 1).symm (b₀, b₁)))).1 1 = b₀ 0 ∧
          (splitBasis 2 1 ((splitBasis 1 2).symm (z, (splitBasis 1 1).symm (b₀, b₁)))).2 = b₁ := by
        intro b₀ b₁
        refine ⟨split11_symm_0 _ _, split11_symm_1 _ _, ?_, ?_, ?_⟩
        · rw [splitBasis_apply_fst, splitBasis_symm_apply_lt _ _ _ (by decide)]; rfl
        · rw [splitBasis_apply_fst, splitBasis_symm_apply_ge _ _ _ (by decide)]
          exact split11_symm_0 b₀ b₁
        · funext i; fin_cases i; dsimp only
          rw [splitBasis_apply_snd, splitBasis_symm_apply_ge _ _ _ (by decide)]
          exact split11_symm_1 b₀ b₁
      simp_rw [(hev _ _).1, (hev _ _).2.1, (hev _ _).2.2.1, (hev _ _).2.2.2.1, (hev _ _).2.2.2.2]
      rw [Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single u]
        · have hu_eq : z 0 = u 0 ↔ u = z :=
            ⟨fun h ↦ by funext i; fin_cases i; exact h.symm, fun h ↦ congr_fun h.symm 0⟩
          by_cases h : u = z
          · subst h; simp
          · have h0 : z 0 ≠ u 0 := fun hx ↦ h (hu_eq.mp hx); simp [h, h0]
        · intro b₁ _ hb₁; simp [hb₁.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro b₀ _ hb₀
        have hne : z 0 ≠ b₀ 0 := fun h ↦ hb₀ (by funext i; fin_cases i; exact h.symm)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ ha; simp [ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | cup_symm =>
    ext u z
    simp only [interp_seq, interp_swap, interp_cup, swapMatNNReal_eq_detMat, Matrix.mul_apply,
      detMatNNReal_apply, cupMatNNReal_apply]
    set w0 : QubitBasis 2 := fun i ↦ if i = 0 then u 1 else u 0
    have hiff : ∀ w : QubitBasis 2, u = (fun i ↦ if i = 0 then w 1 else w 0) ↔ w = w0 := by
      intro w
      constructor
      · intro h; funext i; fin_cases i
        · exact (congr_fun h 1).symm
        · exact (congr_fun h 0).symm
      · intro h; subst h; funext i; fin_cases i <;> rfl
    rw [Finset.sum_eq_single w0]
    · rw [show (if u = (fun i ↦ if i = 0 then w0 1 else w0 0) then (1 : ℝ≥0) else 0) = 1 from
        by simp [(hiff w0).mpr rfl]]
      have h0 : w0 0 = u 1 := rfl
      have h1 : w0 1 = u 0 := rfl
      simp only [one_mul, h0, h1, eq_comm]
    · intro w _ hw
      have hne : u ≠ fun i ↦ if i = 0 then w 1 else w 0 := fun h ↦ hw ((hiff w).mp h)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | cap_symm =>
    ext u z
    simp only [interp_seq, interp_swap, interp_cap, swapMatNNReal_eq_detMat, mul_detMatNNReal,
      capMatNNReal_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, eq_comm]
  | gSpider_perm_in _ _ =>
    ext u z
    simp only [interp_seq, interp_permDiag, interp_gSpider, mul_detMatNNReal,
      gSpiderMatNNReal_apply, permBasis_eq_zero_iff, permBasis_eq_one_iff]
  | gSpider_perm_out _ _ =>
    ext u z
    simp only [interp_seq, interp_permDiag, interp_gSpider, mul_perm_detMatNNReal,
      gSpiderMatNNReal_apply, permBasis_eq_zero_iff, permBasis_eq_one_iff]
  | rSpider_perm_in _ _ =>
    ext u z
    simp only [interp_seq, interp_permDiag, interp_rSpider, mul_detMatNNReal,
      rSpiderMatNNReal_apply, parityZMod_permBasis]
  | rSpider_perm_out _ _ =>
    ext u z
    simp only [interp_seq, interp_permDiag, interp_rSpider, mul_perm_detMatNNReal,
      rSpiderMatNNReal_apply, parityZMod_permBasis]
  | gSpider_cap_bend n m μ => exact sound_gSpider_cap_bend n m μ
  | gSpider_cup_bend n m μ => exact sound_gSpider_cup_bend n m μ
  | rSpider_cap_bend n m p => exact sound_rSpider_cap_bend n m p
  | rSpider_cup_bend n m p => exact sound_rSpider_cup_bend n m p
  | scalar_one =>
    ext u z; have hu : u = z := funext fun i ↦ Fin.elim0 i; simp [hu]
  | scalar_mul s t =>
    ext u z
    simp only [interp_seq, interp_scalar, Matrix.mul_apply, Matrix.of_apply]
    rw [sum_qubitBasis_zero]
    exact NNReal.coe_inj.mpr (mul_comm t s)
  | scalar_par s t =>
    ext u z
    simp only [interp_castDiag, interp_par, interp_scalar, castMat_apply, tensorMat_apply,
      Matrix.of_apply]
  | scalar_zero_absorb _ _ => simp only [interp_scaleDiag, zero_smul]
  | gSpider_zero_zero μ =>
    ext u z
    have hu0 : u = 0 := funext fun i ↦ Fin.elim0 i
    have hz0 : z = 0 := funext fun i ↦ Fin.elim0 i
    have hu1 : u = (fun _ ↦ 1) := funext fun i ↦ Fin.elim0 i
    have hz1 : z = (fun _ ↦ 1) := funext fun i ↦ Fin.elim0 i
    simp only [interp_gSpider, interp_scalar, gSpiderMatNNReal_apply, Matrix.of_apply, pow_zero,
      eq_true (⟨hu0, hz0⟩ : u = 0 ∧ z = 0),
      eq_true (⟨hu1, hz1⟩ : u = (fun _ ↦ 1) ∧ z = (fun _ ↦ 1)), ↓reduceIte]
    rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm]
  | rSpider_zero_zero p =>
    ext u z
    simp only [interp_rSpider, interp_scalar, rSpiderMatNNReal_apply, Matrix.of_apply, pow_zero,
      div_one, parityZMod_zero_dim, add_zero, ↓reduceIte]
  | f1 n₁ m₁ n₂ m₂ μ ν => exact sound_f1 n₁ m₁ n₂ m₂ μ ν
  | f1_loop n m μ =>
    ext u z
    simp only [interp_seq, interp_castDiag, interp_par, interp_gSpider, interp_idDiag, interp_cap,
      interp_scaleDiag, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, castMat_apply,
      tensorMat_apply, gSpiderMatNNReal_apply, capMatNNReal_apply, Matrix.one_apply,
      castBasis_symm_rfl_apply, splitBasis_zero_right_fst_raw]
    have hsum := Equiv.sum_comp (M := ℝ≥0) (splitBasis m 2).symm
      (fun w : QubitBasis (m + 2) ↦
        ((if u = (splitBasis m 2 w).1 then (1 : ℝ≥0) else 0) *
          if (splitBasis m 2 w).2 0 = (splitBasis m 2 w).2 1 then 2 else 0) *
        ((2 : ℝ≥0) ^ n / 2 *
          ((if w = 0 ∧ z = 0 then 1 else 0) +
            if w = (fun _ ↦ 1) ∧ z = (fun _ ↦ 1) then μ else 0)))
    rw [← hsum, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single u]
    · simp only [↓reduceIte, one_mul]
      have hsum2 := Equiv.sum_comp (M := ℝ≥0) (splitBasis 1 1).symm
        (fun c : QubitBasis 2 ↦
          (if c 0 = c 1 then (2 : ℝ≥0) else 0) *
            ((2 : ℝ≥0) ^ n / 2 *
              ((if (splitBasis m 2).symm (u, c) = 0 ∧ z = 0 then 1 else 0) +
                if (splitBasis m 2).symm (u, c) = (fun _ ↦ 1) ∧ z = (fun _ ↦ 1) then μ else 0)))
      rw [← hsum2, Fintype.sum_prod_type]
      simp_rw [sum_qubitBasis_one]
      have h01 : (0 : ZMod 2) ≠ 1 := zero_ne_one
      have hc00 : (splitBasis 1 1).symm (0, 0) = 0 :=
        (splitBasis_symm_eq_zero_iff 0 0).mpr ⟨rfl, rfl⟩
      have hc11 : (splitBasis 1 1).symm (fun _ ↦ 1, fun _ ↦ 1) = (fun _ ↦ 1) :=
        (splitBasis_symm_eq_one_iff (fun _ ↦ 1) (fun _ ↦ 1)).mpr ⟨rfl, rfl⟩
      have hne2 : (0 : QubitBasis 2) ≠ (fun _ ↦ 1) := fun h ↦ zero_ne_one (congr_fun h 0)
      simp only [split11_symm_0, split11_symm_1, Pi.zero_apply, h01, h01.symm, ↓reduceIte,
        zero_mul, add_zero, zero_add, hc00, hc11, splitBasis_symm_eq_zero_iff,
        splitBasis_symm_eq_one_iff, hne2, hne2.symm, and_true, and_false, false_and]
      push_cast; ring
    · intro a _ ha; simp [ha.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | f2 n₁ m₁ n₂ m₂ p q => exact sound_f2 n₁ m₁ n₂ m₂ p q
  | f2_loop n m p =>
    ext u z
    simp only [interp_seq, interp_castDiag, interp_par, interp_rSpider, interp_idDiag, interp_cap,
      Matrix.mul_apply, castMat_apply, tensorMat_apply, rSpiderMatNNReal_apply, capMatNNReal_apply,
      Matrix.one_apply, castBasis_symm_rfl_apply, splitBasis_zero_right_fst_raw]
    have hsum := Equiv.sum_comp (M := ℝ≥0) (splitBasis m 2).symm
      (fun w : QubitBasis (m + 2) ↦
        ((if u = (splitBasis m 2 w).1 then (1 : ℝ≥0) else 0) *
          if (splitBasis m 2 w).2 0 = (splitBasis m 2 w).2 1 then 2 else 0) *
        ((2 : ℝ≥0) / (2 : ℝ≥0) ^ (m + 2) *
          if parityZMod w + parityZMod z = 0 then p.compl.val else p.val))
    rw [← hsum, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single u]
    · simp only [↓reduceIte, one_mul]
      have hsum2 := Equiv.sum_comp (M := ℝ≥0) (splitBasis 1 1).symm
        (fun c : QubitBasis 2 ↦
          (if c 0 = c 1 then (2 : ℝ≥0) else 0) *
            ((2 : ℝ≥0) / (2 : ℝ≥0) ^ (m + 2) *
              if parityZMod ((splitBasis m 2).symm (u, c)) + parityZMod z = 0
                then p.compl.val else p.val))
      rw [← hsum2, Fintype.sum_prod_type]
      simp_rw [sum_qubitBasis_one]
      have h01 : (0 : ZMod 2) ≠ 1 := zero_ne_one
      have hpar00 : parityZMod ((splitBasis 1 1).symm (0, 0)) = 0 := by
        rw [parityZMod_splitBasis, Equiv.apply_symm_apply]; simp [parityZMod_one]
      have hpar11 : parityZMod ((splitBasis 1 1).symm (fun _ ↦ 1, fun _ ↦ 1)) = 0 := by
        rw [parityZMod_splitBasis, Equiv.apply_symm_apply]; simp [parityZMod_one, zmod2_one_add_one]
      simp only [split11_symm_0, split11_symm_1, Pi.zero_apply, h01, h01.symm, ↓reduceIte,
        zero_mul, add_zero, zero_add]
      simp_rw [parityZMod_splitBasis (n := m) (m := 2), Equiv.apply_symm_apply, hpar00, hpar11,
        add_zero]
      set val : ℝ≥0 := if parityZMod u + parityZMod z = 0 then p.compl.val else p.val
      change ((2 * ((2 : ℝ≥0) / (2 : ℝ≥0) ^ (m + 2) * val) +
          2 * ((2 : ℝ≥0) / (2 : ℝ≥0) ^ (m + 2) * val) : ℝ≥0) : ℝ) =
        (((2 : ℝ≥0) / (2 : ℝ≥0) ^ m * val : ℝ≥0) : ℝ)
      push_cast; rw [pow_add]; field_simp; ring
    · intro a _ ha; simp [ha.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | v1 =>
    ext u z
    simp only [interp_gSpider, interp_wire, gSpiderMatNNReal_apply, Matrix.one_apply, pow_one,
      div_self (by norm_num : (2 : ℝ≥0) ≠ 0), one_mul]
    have h01 : (0 : QubitBasis 1) ≠ (fun _ ↦ 1) := fun h ↦ zero_ne_one (congr_fun h 0)
    rcases zmod2_eq_zero_or_one (u 0) with hu | hu <;>
      rcases zmod2_eq_zero_or_one (z 0) with hz | hz
    · have hu0 : u = 0 := by funext i; fin_cases i; exact hu
      have hz0 : z = 0 := by funext i; fin_cases i; exact hz
      simp [hu0, hz0, h01]
    · have hu0 : u = 0 := by funext i; fin_cases i; exact hu
      have hz1 : z = (fun _ ↦ 1) := by funext i; fin_cases i; exact hz
      simp [hu0, hz1, h01, h01.symm]
    · have hu1 : u = (fun _ ↦ 1) := by funext i; fin_cases i; exact hu
      have hz0 : z = 0 := by funext i; fin_cases i; exact hz
      simp [hu1, hz0, h01, h01.symm]
    · have hu1 : u = (fun _ ↦ 1) := by funext i; fin_cases i; exact hu
      have hz1 : z = (fun _ ↦ 1) := by funext i; fin_cases i; exact hz
      simp [hu1, hz1, h01.symm]
  | v2 =>
    ext u z
    simp only [interp_rSpider, interp_wire, rSpiderMatNNReal_apply, Matrix.one_apply, pow_one,
      div_self (by norm_num : (2 : ℝ≥0) ≠ 0), one_mul, parityZMod_one, Prob.compl_zero,
      Prob.one_val, Prob.zero_val]
    have hiff : u 0 + z 0 = 0 ↔ u = z := by
      rw [zmod2_parity_sum]
      exact ⟨fun h ↦ by funext i; fin_cases i; exact h, fun h ↦ congr_fun h 0⟩
    by_cases h : u = z
    · rw [hiff.mpr h, h]; simp
    · have hne : u 0 + z 0 ≠ 0 := fun hx ↦ h (hiff.mp hx); simp [h, hne]
  | b1 =>
    simp only [interp_seq, interp_par, interp_castDiag, interp_wire, interp_swap,
      interp_rSpider_21_zero, interp_gSpider_12_one, swapMatNNReal_eq_detMat, ← detMatNNReal_id,
      detMatNNReal_tensor, detMatNNReal_cast, detMatNNReal_mul]
    apply detMatNNReal_congr; intro z; funext i
    have hst : ∀ a b : QubitBasis 2,
        (splitBasis 2 2).symm (a, b) 0 = a 0 ∧ (splitBasis 2 2).symm (a, b) 1 = a 1 ∧
        (splitBasis 2 2).symm (a, b) 2 = b 0 ∧ (splitBasis 2 2).symm (a, b) 3 = b 1 := by
      intro a b
      exact ⟨splitBasis_symm_apply_lt a b (0 : Fin 4) (by decide),
        splitBasis_symm_apply_lt a b (1 : Fin 4) (by decide),
        splitBasis_symm_apply_ge a b (2 : Fin 4) (by decide),
        splitBasis_symm_apply_ge a b (3 : Fin 4) (by decide)⟩
    have hl : ∀ w : QubitBasis (2 + 2),
        (splitBasis 1 (2 + 1) ((castBasis (by omega : 1 + (2 + 1) = 2 + 2)).symm w)).1 0 = w 0 ∧
        (splitBasis 2 1 (splitBasis 1 (2 + 1)
          ((castBasis (by omega : 1 + (2 + 1) = 2 + 2)).symm w)).2).1 0 = w 1 ∧
        (splitBasis 2 1 (splitBasis 1 (2 + 1)
          ((castBasis (by omega : 1 + (2 + 1) = 2 + 2)).symm w)).2).1 1 = w 2 ∧
        (splitBasis 2 1 (splitBasis 1 (2 + 1)
          ((castBasis (by omega : 1 + (2 + 1) = 2 + 2)).symm w)).2).2 0 = w 3 := by
      intro w
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [splitBasis_apply_fst, castBasis_symm_apply]; rfl
      · rw [splitBasis_apply_fst, splitBasis_apply_snd, castBasis_symm_apply]; rfl
      · rw [splitBasis_apply_fst, splitBasis_apply_snd, castBasis_symm_apply]; rfl
      · rw [splitBasis_apply_snd, splitBasis_apply_snd, castBasis_symm_apply]; rfl
    have hr : ∀ (x₀ : QubitBasis 1) (x₁₂ : QubitBasis 2) (x₃ : QubitBasis 1),
        castBasis (by omega : 1 + (2 + 1) = 2 + 2)
          ((splitBasis 1 (2 + 1)).symm (x₀, (splitBasis 2 1).symm (x₁₂, x₃))) 0 = x₀ 0 ∧
        castBasis (by omega : 1 + (2 + 1) = 2 + 2)
          ((splitBasis 1 (2 + 1)).symm (x₀, (splitBasis 2 1).symm (x₁₂, x₃))) 1 = x₁₂ 0 ∧
        castBasis (by omega : 1 + (2 + 1) = 2 + 2)
          ((splitBasis 1 (2 + 1)).symm (x₀, (splitBasis 2 1).symm (x₁₂, x₃))) 2 = x₁₂ 1 ∧
        castBasis (by omega : 1 + (2 + 1) = 2 + 2)
          ((splitBasis 1 (2 + 1)).symm (x₀, (splitBasis 2 1).symm (x₁₂, x₃))) 3 = x₃ 0 := by
      intro x₀ x₁₂ x₃
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [castBasis_apply, splitBasis_symm_apply_lt _ _ _ (by decide)]; rfl
      · rw [castBasis_apply, splitBasis_symm_apply_ge _ _ _ (by decide),
          splitBasis_symm_apply_lt _ _ _ (by decide)]; rfl
      · rw [castBasis_apply, splitBasis_symm_apply_ge _ _ _ (by decide),
          splitBasis_symm_apply_lt _ _ _ (by decide)]; rfl
      · rw [castBasis_apply, splitBasis_symm_apply_ge _ _ _ (by decide),
          splitBasis_symm_apply_ge _ _ _ (by decide)]; rfl
    have hca : (Fin.castAdd 2 0 : Fin (2 + 2)) = 0 ∧ (Fin.castAdd 2 1 : Fin (2 + 2)) = 1 ∧
        (Fin.natAdd 2 0 : Fin (2 + 2)) = 2 ∧ (Fin.natAdd 2 1 : Fin (2 + 2)) = 3 ∧
        (Fin.castAdd 1 0 : Fin (1 + 1)) = 0 ∧ (Fin.natAdd 1 0 : Fin (1 + 1)) = 1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
    fin_cases i
    · change z 0 + z 1 = (splitBasis 1 1).symm _ 0
      rw [split11_symm_0]
      simp only [Function.comp_apply, splitBasis_apply_fst, splitBasis_apply_snd, id_eq,
        hca.1, hca.2.1, hca.2.2.2.2.1, hca.2.2.2.2.2, (hr _ _ _).1, (hr _ _ _).2.1,
        (hl _).1, (hst _ _).1, ↓reduceIte]
      rw [castBasis_symm_apply,
        show (finCongr (by omega : 1 + (2 + 1) = 2 + 2) (Fin.natAdd 1 (Fin.castAdd 1 1)) :
          Fin (2 + 2)) = 2 by decide, (hst _ _).2.2.1]
    · change z 0 + z 1 = (splitBasis 1 1).symm _ 1
      rw [split11_symm_1]
      simp only [Function.comp_apply, splitBasis_apply_fst, splitBasis_apply_snd, id_eq,
        hca.2.2.1, hca.2.2.2.1, hca.2.2.2.2.1, hca.2.2.2.2.2, (hr _ _ _).2.2.1,
        (hr _ _ _).2.2.2, (hl _).2.2.2, (hst _ _).2.2.2,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      rw [castBasis_symm_apply,
        show (finCongr (by omega : 1 + (2 + 1) = 2 + 2) (Fin.natAdd 1 (Fin.castAdd 1 0)) :
          Fin (2 + 2)) = 1 by decide, (hst _ _).2.1]
  | b2 =>
    have hg10 : (gSpider 1 0 1).interp = detMatNNReal (fun _ ↦ (0 : QubitBasis 0)) := by
      have h := interp_gDiscard 1
      ext u z
      have h' := congr_fun (congr_fun h u) z
      rw [gDiscard_succ, gDiscard_zero] at h'
      simp only [interp_castDiag, interp_par, interp_empty, castMat_apply,
        tensorMat_apply, Matrix.one_apply, detMatNNReal_apply, castBasis_symm_rfl_apply] at h'
      have h1 : (splitBasis 0 0 u).1 = (splitBasis 0 1 z).1 := funext fun i ↦ Fin.elim0 i
      have hu2 : (splitBasis 0 0 u).2 = u := funext fun i ↦ Fin.elim0 i
      have hz2 : (splitBasis 0 1 z).2 = z := by
        funext i; rw [splitBasis_apply_snd]; congr 1; ext; simp
      rw [h1, hu2, hz2] at h'
      simp only [↓reduceIte, one_mul] at h'
      simpa [detMatNNReal_apply] using congr_arg (fun x : ℝ≥0 ↦ (x : ℝ)) h'
    have hr01 : (rSpider 0 1 Prob.zero).interp = detMatNNReal (fun _ ↦ (0 : QubitBasis 1)) := by
      rw [← Prob.ofBit_zero, interp_rSpider_01_ofBit 0]
      apply detMatNNReal_congr; intro z; rfl
    simp only [interp_seq, interp_rSpider_21_zero, interp_gSpider_12_one, hg10, hr01,
      detMatNNReal_mul]
    apply detMatNNReal_congr; intro z; funext i; fin_cases i
    simp only [Function.comp_apply, Pi.zero_apply]
    exact (zmod2_parity_sum (z 0) (z 0)).mpr rfl
  | b3_copy b =>
    simp only [interp_seq, interp_castDiag, interp_par, interp_rSpider_01_ofBit,
      interp_gSpider_12_one, detMatNNReal_mul, detMatNNReal_tensor, detMatNNReal_cast]
    apply detMatNNReal_congr; intro z; funext i
    fin_cases i
    · change b = castBasis rfl ((splitBasis 1 1).symm (fun _ ↦ b, fun _ ↦ b)) 0
      rw [castBasis_rfl, Equiv.refl_apply, split11_symm_0]
    · change b = castBasis rfl ((splitBasis 1 1).symm (fun _ ↦ b, fun _ ↦ b)) 1
      rw [castBasis_rfl, Equiv.refl_apply, split11_symm_1]
  | b3_erase b =>
    ext u z
    simp only [interp_seq, interp_gSpider, interp_rSpider, interp_empty, Matrix.mul_apply,
      gSpiderMatNNReal_apply, rSpiderMatNNReal_apply, Matrix.one_apply, pow_one,
      div_self (by norm_num : (2 : ℝ≥0) ≠ 0), one_mul, parityZMod_one, parityZMod_zero_dim,
      add_zero]
    rw [sum_qubitBasis_one]
    have huz : u = z := funext fun i ↦ Fin.elim0 i
    have h01' : (0 : QubitBasis 0) = (fun _ ↦ 1) := funext fun i ↦ Fin.elim0 i
    have h01 : (0 : QubitBasis 1) ≠ (fun _ ↦ 1) := fun h ↦ zero_ne_one (congr_fun h 0)
    rw [huz]
    have hz0 : z = 0 := funext fun i ↦ Fin.elim0 i
    rw [hz0]
    simp only [eq_true h01', h01, h01.symm, ↓reduceIte, Pi.zero_apply, one_ne_zero]
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp
  | b4_copy =>
    ext u z
    simp only [interp_seq, interp_castDiag, interp_par, interp_rSpider, interp_gSpider,
      Matrix.mul_apply, castMat_apply, tensorMat_apply, rSpiderMatNNReal_apply,
      gSpiderMatNNReal_apply, pow_zero, Prob.compl_zero, Prob.one_val, Prob.zero_val,
      castBasis_symm_rfl_apply]
    rw [sum_qubitBasis_one]
    have h01 : (0 : QubitBasis 1) ≠ (fun _ ↦ 1) := fun h ↦ zero_ne_one (congr_fun h 0)
    have hz0 : z = 0 := funext fun i ↦ Fin.elim0 i
    have h00 : (0 : QubitBasis 0) = (fun _ ↦ 1) := funext fun i ↦ Fin.elim0 i
    have hz1' : (splitBasis 0 0 (0 : QubitBasis 0)).1 = 0 := funext fun i ↦ Fin.elim0 i
    have hz2' : (splitBasis 0 0 (0 : QubitBasis 0)).2 = 0 := funext fun i ↦ Fin.elim0 i
    rw [hz0, hz1', hz2']
    simp only [eq_true h00, h01, h01.symm, ↓reduceIte, add_zero, zero_add, and_true, mul_one,
      parityZMod_one, Pi.zero_apply]
    have hpar : parityZMod u = u 0 + u 1 := by
      have h := parityZMod_splitBasis (n := 1) (m := 1) u
      rw [parityZMod_one, parityZMod_one, splitBasis_apply_fst, splitBasis_apply_snd] at h
      exact h
    rw [hpar]
    rcases zmod2_eq_zero_or_one (u 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (u 1) with h1 | h1
    · have ha : (splitBasis 1 1 u).1 = 0 := by
        funext i; fin_cases i; dsimp only; rw [splitBasis_apply_fst]; exact h0
      have hb : (splitBasis 1 1 u).2 = 0 := by
        funext i; fin_cases i; dsimp only; rw [splitBasis_apply_snd]; exact h1
      simp only [h0, h1, ha, hb, h01, ↓reduceIte, add_zero, zero_add, one_ne_zero, mul_zero,
        mul_one]; norm_num
    · have ha : (splitBasis 1 1 u).1 = 0 := by
        funext i; fin_cases i; dsimp only; rw [splitBasis_apply_fst]; exact h0
      have hb : (splitBasis 1 1 u).2 = (fun _ ↦ 1) := by
        funext i; fin_cases i; dsimp only; rw [splitBasis_apply_snd]; exact h1
      simp only [h0, h1, ha, hb, h01, h01.symm, ↓reduceIte, add_zero, zero_add, one_ne_zero,
        zmod2_one_add_one, mul_zero, mul_one]; norm_num
    · have ha : (splitBasis 1 1 u).1 = (fun _ ↦ 1) := by
        funext i; fin_cases i; dsimp only; rw [splitBasis_apply_fst]; exact h0
      have hb : (splitBasis 1 1 u).2 = 0 := by
        funext i; fin_cases i; dsimp only; rw [splitBasis_apply_snd]; exact h1
      simp only [h0, h1, ha, hb, h01, h01.symm, ↓reduceIte, add_zero, zero_add, one_ne_zero,
        zmod2_one_add_one, mul_zero, mul_one]; norm_num
    · have ha : (splitBasis 1 1 u).1 = (fun _ ↦ 1) := by
        funext i; fin_cases i; dsimp only; rw [splitBasis_apply_fst]; exact h0
      have hb : (splitBasis 1 1 u).2 = (fun _ ↦ 1) := by
        funext i; fin_cases i; dsimp only; rw [splitBasis_apply_snd]; exact h1
      simp only [h0, h1, ha, hb, h01.symm, ↓reduceIte, zero_add, one_ne_zero,
        zmod2_one_add_one, mul_zero, mul_one]; norm_num
  | b4_erase =>
    ext u z
    simp only [interp_seq, interp_rSpider, interp_gSpider, interp_empty, Matrix.mul_apply,
      rSpiderMatNNReal_apply, gSpiderMatNNReal_apply, Matrix.one_apply, pow_zero, div_one,
      parityZMod_zero_dim, zero_add, parityZMod_one, Prob.compl_zero, Prob.one_val, Prob.zero_val]
    rw [sum_qubitBasis_one]
    have huz : u = z := funext fun i ↦ Fin.elim0 i
    have hz0 : z = 0 := funext fun i ↦ Fin.elim0 i
    have h00 : (0 : QubitBasis 0) = (fun _ ↦ 1) := funext fun i ↦ Fin.elim0 i
    have h01 : (0 : QubitBasis 1) ≠ (fun _ ↦ 1) := fun h ↦ zero_ne_one (congr_fun h 0)
    rw [huz, hz0]
    simp only [eq_true h00, h01, h01.symm, ↓reduceIte, Pi.zero_apply, one_ne_zero,
      and_true, add_zero, zero_add, mul_zero, mul_one]
    norm_num
  | rule_m μ =>
    ext u z
    simp only [interp_gSpider, interp_scaleDiag, interp_rSpider, Matrix.smul_apply, smul_eq_mul,
      gSpiderMatNNReal_apply, rSpiderMatNNReal_apply, pow_zero, pow_one,
      div_self (by norm_num : (2 : ℝ≥0) ≠ 0), one_mul, parityZMod_one, parityZMod_zero_dim,
      add_zero, Prob.fromParam_val, Prob.fromParam_compl_val]
    have hz0 : z = 0 := funext fun i ↦ Fin.elim0 i
    have h00 : (0 : QubitBasis 0) = (fun _ ↦ 1) := funext fun i ↦ Fin.elim0 i
    have h01 : (0 : QubitBasis 1) ≠ (fun _ ↦ 1) := fun h ↦ zero_ne_one (congr_fun h 0)
    have hpos : (1 : ℝ≥0) + μ ≠ 0 := by positivity
    rw [hz0]
    rcases zmod2_eq_zero_or_one (u 0) with hu | hu
    · have hu0 : u = 0 := by funext i; fin_cases i; exact hu
      rw [hu, hu0]
      simp only [eq_true h00, h01, ↓reduceIte, and_true, add_zero, mul_one]
      rw [div_mul_div_comm, mul_one, mul_comm (2 : ℝ≥0) (1 + μ), ← div_div, div_self hpos]
    · have hu1 : u = (fun _ ↦ 1) := by funext i; fin_cases i; exact hu
      rw [hu, hu1]
      simp only [eq_true h00, h01.symm, one_ne_zero, ↓reduceIte, and_true, zero_add]
      rw [div_mul_div_comm, mul_comm (2 : ℝ≥0) (1 + μ), mul_div_mul_left _ _ hpos,
        div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm]
  | rule_l _ hmu =>
    ext u z
    rw [interp_ruleLLHS, interp_ruleLRHS hmu]

end DecZX
end Papers.arxiv_2508_04296
