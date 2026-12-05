module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dengming Xu, Mengmeng LI, "Multilevel
   constructions of constant dimension codes based on one-factorization of complete graphs",
   arXiv:2510.27071 (v1), https://arxiv.org/abs/2510.27071v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27071.CardinalityB
public import Papers.arxiv_2510_27071.CardinalityC

/-!
# Main Theorem 3.2: Lower Bounds on $\overline{A}_q((n+3)t, 4t, 3t)$

This module formalizes Theorem 3.2 (`\label{myth2}`, lines 780–805) of Xu and Li
(`arXiv:2510.27071v1`), assembling:
- Lemma 2.15 (`exists_weightTwoPartition`),
- MRD codes $D_A$, $\mathcal{M}$, and $\mathcal{N}$ (`exists_isLinearMRDCode`),
- Component $\mathscr{B}$ FDRMCs (`exists_isFDRMC_residualDiagramB`, `ncard_codeB_eq`),
- Component $\mathscr{C}$ FDRMCs (`exists_isFDRMC_residualDiagramC`, `ncard_codeC_eq`), and
- Theorem 3.1 (`theorem3_1_constructedCodeD`),

to prove `maxLMRDCodeCard_ge_of_ge_six` (Theorem 3.2(1), $n \ge 6$) and
`maxLMRDCodeCard_ge_of_eq_five` (Theorem 3.2(2), $n = 5$) for every prime power $q = |F|$ with
$q^{2t} \ge s$, where $s = n - 1$ for even $n$ and $s = n$ for odd $n$.
-/

@[expose] public section

namespace Papers.arxiv_2510_27071

/-- Exact closed-form lower bound expression of Theorem 3.2(1) (`\label{myth2}`, $n \ge 6$,
lines 784–793). -/
def mainBoundGeSix (n t q : ℕ) : ℕ :=
  let N :=
    q ^ ((t ^ 2 + t) * n - (13 * t ^ 2 / 4 + 5 * t / 2)) +
    q ^ ((t ^ 2 + t) * n - (13 * t ^ 2 / 4 + 3 * t)) +
    2 * q ^ ((t ^ 2 + t) * n - (7 * t ^ 2 / 2 + 5 * t / 2)) +
    2 * q ^ ((t ^ 2 + t) * n - (7 * t ^ 2 / 2 + 3 * t)) +
    q ^ ((t ^ 2 + t) * n - (15 * t ^ 2 / 4 + 5 * t / 2)) +
    q ^ ((t ^ 2 + t) * n - (15 * t ^ 2 / 4 + 3 * t))
  if t = 2 then
    if 3 ≤ q then
      q ^ (6 * n) +
        (∑ i ∈ Finset.Ico 1 (n - 3), ∑ j ∈ Finset.Ico (i + 1) (n + 1),
          q ^ (2 * (3 * n - i - 1 - 2 * j))) +
        q ^ (6 * n - 18) + 3 * q ^ (6 * n - 19) + 3 * q ^ (6 * n - 20) + q ^ (6 * n - 21) +
        q ^ 12 + q ^ 8 + 2 * q ^ 4 + q ^ 2 + 1
    else
      q ^ (6 * n) +
        (∑ i ∈ Finset.Ico 1 (n - 3), ∑ j ∈ Finset.Ico (i + 1) (n + 1),
          q ^ (2 * (3 * n - i - 1 - 2 * j))) +
        q ^ (6 * n - 18) + 3 * q ^ (6 * n - 19) +
        q ^ 12 + q ^ 8 + 2 * q ^ 4 + q ^ 2 + 1
  else
    q ^ (n * t * (t + 1)) +
      (∑ i ∈ Finset.Ico 1 (n - 3), ∑ j ∈ Finset.Ico (i + 1) (n + 1),
        q ^ ((n - i - 1) * t + (n - j) * t ^ 2)) +
      q ^ (2 * t ^ 2 + 2 * t) + q ^ (t ^ 2 + 2 * t) + 2 * q ^ (2 * t) + q ^ t + N + 1

/-- Exact closed-form lower bound expression of Theorem 3.2(2) (`\label{myth2}`, $n = 5$,
lines 794–803). -/
def mainBoundEqFive (t q : ℕ) : ℕ :=
  if t = 2 then
    if 3 ≤ q then
      q ^ 30 + q ^ 18 + q ^ 14 + q ^ 12 + 7 * q ^ 10 + 2 * q ^ 9 + q ^ 8 + q ^ 6 +
        2 * q ^ 4 + q ^ 2 + 1
    else
      q ^ 30 + q ^ 18 + q ^ 14 + q ^ 12 + 5 * q ^ 10 + q ^ 8 + q ^ 6 +
        2 * q ^ 4 + q ^ 2 + 1
  else
    if 4 ≤ q then
      q ^ (5 * t * (t + 1)) +
        (∑ j ∈ Finset.Ico 2 6, q ^ (3 * t + (5 - j) * t ^ 2)) +
        q ^ (t ^ 2 + 3 * t) + q ^ (t ^ 2 + 2 * t) +
        2 * q ^ (t ^ 2 + 5 * t / 2) + 4 * q ^ (3 * t ^ 2 / 4 + 5 * t / 2) +
        q ^ (7 * t / 2) + q ^ (3 * t) + 2 * q ^ (2 * t) + q ^ t + 1
    else
      q ^ (5 * t * (t + 1)) +
        (∑ j ∈ Finset.Ico 2 6, q ^ (3 * t + (5 - j) * t ^ 2)) +
        q ^ (t ^ 2 + 3 * t) +
        2 * q ^ (t ^ 2 + 5 * t / 2) + 4 * q ^ (3 * t ^ 2 / 4 + 5 * t / 2) +
        q ^ (7 * t / 2) + 2 * q ^ (3 * t) + 2 * q ^ (2 * t) + q ^ t + 1

private lemma classCIndices_def_local (q t : ℕ) :
    classCIndices q t = if 8 ≤ q ^ t then Finset.univ else
      Finset.univ.filter (fun m : Fin 8 ↦ m.val < 4) := rfl

private lemma numClasses_def_local (n : ℕ) :
    numClasses n = if Even n then n - 1 else n := rfl

private lemma cardBFormula_def_local (n t q : ℕ) :
    cardBFormula n t q =
      if 6 ≤ n then
        (∑ i ∈ Finset.range (n - 4), ∑ j ∈ Finset.Ico (i + 1) n,
            q ^ ((n - i - 2) * t + (n - 1 - j) * t ^ 2)) +
          q ^ (2 * t ^ 2 + 2 * t) + q ^ (t ^ 2 + 2 * t) + 2 * q ^ (2 * t) + q ^ t + 1
      else if t = 2 then
        q ^ 18 + q ^ 14 + 2 * q ^ 10 + q ^ 8 + q ^ 6 + 2 * q ^ 4 + q ^ 2 + 1
      else if 4 ≤ q then
        (∑ j ∈ Finset.Ico 1 5, q ^ (3 * t + (4 - j) * t ^ 2)) +
          q ^ (t ^ 2 + 3 * t) + q ^ (t ^ 2 + 2 * t) + 2 * q ^ (2 * t) + q ^ t + 1
      else
        (∑ j ∈ Finset.Ico 1 5, q ^ (3 * t + (4 - j) * t ^ 2)) +
          q ^ (t ^ 2 + 3 * t) + q ^ (3 * t) + 2 * q ^ (2 * t) + q ^ t + 1 := rfl

private lemma cardCFormula_def_local (n t q : ℕ) :
    cardCFormula n t q =
      let N :=
        q ^ ((t ^ 2 + t) * n - (13 * t ^ 2 / 4 + 5 * t / 2)) +
        q ^ ((t ^ 2 + t) * n - (13 * t ^ 2 / 4 + 3 * t)) +
        2 * q ^ ((t ^ 2 + t) * n - (7 * t ^ 2 / 2 + 5 * t / 2)) +
        2 * q ^ ((t ^ 2 + t) * n - (7 * t ^ 2 / 2 + 3 * t)) +
        q ^ ((t ^ 2 + t) * n - (15 * t ^ 2 / 4 + 5 * t / 2)) +
        q ^ ((t ^ 2 + t) * n - (15 * t ^ 2 / 4 + 3 * t))
      if 6 ≤ n then
        if t = 2 then
          if 3 ≤ q then q ^ (6 * n - 18) + 3 * q ^ (6 * n - 19) + 3 * q ^ (6 * n - 20) +
              q ^ (6 * n - 21)
          else q ^ (6 * n - 18) + 3 * q ^ (6 * n - 19)
        else N
      else
        if t = 2 then
          if 3 ≤ q then q ^ 12 + 5 * q ^ 10 + 2 * q ^ 9
          else q ^ 12 + 3 * q ^ 10
        else
          2 * q ^ (t ^ 2 + 5 * t / 2) + 4 * q ^ (3 * t ^ 2 / 4 + 5 * t / 2) +
            q ^ (7 * t / 2) + q ^ (3 * t) := rfl

private lemma codeB_def_local {F : Type*} [Field F] {n s t : ℕ}
    (P : Fin s → Finset (Fin n → Fin 2)) (M : Fin s → Matrix (Fin t) (Fin (2 * t)) F)
    (D_B : (Fin n → Fin 2) → Set (Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F)) :
    codeB t P M D_B = ⋃ (i : Fin s) (v ∈ P i), echelonLiftedCode (idVecB n t v)
      (combineQuasiPendingMatrix (w := idVecB n t v) (M i) '' D_B v) := rfl

private lemma codeC_def_local {F : Type*} [Field F] (n t q : ℕ)
    (N : Fin 8 → Matrix (Fin t) (Fin t) F)
    (D_C : Fin 8 → Set (Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F)) :
    codeC n t q N D_C = ⋃ m ∈ classCIndices q t, echelonLiftedCode (idVecC n t m)
      (combineQuasiPendingMatrix (w := idVecC n t m) (padLeftZeroMatrix (N m)) '' D_C m) := rfl

private lemma card_classCIndices_le_pow (q t : ℕ) (hq : 2 ≤ q) (ht : 2 ≤ t) :
    (classCIndices q t).card ≤ q ^ t := by
  by_cases h8 : 8 ≤ q ^ t
  · have hsub : (classCIndices q t).card ≤ 8 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 8)
    exact hsub.trans h8
  · have hlt4 : classCIndices q t = Finset.univ.filter (fun m : Fin 8 ↦ m.val < 4) := by
      rw [classCIndices_def_local, ite_eq_right (fun hle ↦ absurd hle h8)]
    have hcard4 : (classCIndices q t).card = 4 := by rw [hlt4]; decide
    have hpow4 : 4 ≤ q ^ t := calc
      4 = 2 ^ 2 := by decide
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
      _ ≤ q ^ t := Nat.pow_le_pow_right (by omega) ht
    omega

/-- Witness code $\mathscr{D}$ from Theorem 3.1 together with its cardinality decomposition and the
identifying-vector classification of its codewords (used for Theorem 3.2 and Corollary 3.4). -/
theorem exists_constructedCodeD_witness (F : Type*) [Field F] [Finite F]
    {n t : ℕ} (hn : 5 ≤ n) (ht : Even t) (ht2 : 2 ≤ t)
    (hs : let _ : Fintype F := Fintype.ofFinite F; numClasses n ≤ Fintype.card F ^ (2 * t)) :
    let _ : Fintype F := Fintype.ofFinite F
    ∃ D_code : Set (Submodule F (Fin ((n + 3) * t) → F)),
      SubspaceCode.IsConstantDimCode (3 * t) D_code ∧
      SubspaceCode.IsMinDistCode (4 * t) D_code ∧
      ContainsLiftedMRDCode F (3 * t) (2 * t) D_code ∧
      D_code.ncard = Fintype.card F ^ (n * t * (t + 1)) +
        cardBFormula n t (Fintype.card F) + cardCFormula n t (Fintype.card F) ∧
      ∀ U ∈ D_code, identifyingVec U = idVecA n t ∨
        (∃ v ∈ weightTwoVectors n, identifyingVec U = idVecB n t v) ∨
        (∃ m ∈ classCIndices (Fintype.card F) t, identifyingVec U = idVecC n t m) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card.nat_succ_le
  obtain ⟨P, hP⟩ := exists_weightTwoPartition (n := n) (by omega)
  have hcols_A : (n + 3) * t - 3 * t = n * t := by
    rw [Nat.add_mul]; omega
  obtain ⟨D_A, hD_A⟩ := exists_isLinearMRDCode F (3 * t) ((n + 3) * t - 3 * t) (2 * t)
    (by omega) (le_min (by omega) (by rw [hcols_A]; exact Nat.mul_le_mul_right t (by omega)))
  obtain ⟨M_code, hM_code⟩ := exists_isLinearMRDCode F t (2 * t) t (by omega)
    (le_min le_rfl (by omega))
  have hM_card : (M_code : Set (Matrix (Fin t) (Fin (2 * t)) F)).ncard =
      Fintype.card F ^ (2 * t) := by
    have hr := hM_code.isRankMetricCode.1
    rw [mrdBound_of_le (by omega) (by omega), show t + 1 - t = 1 by omega, mul_one] at hr
    exact hr
  have hs_M : numClasses n ≤ Fintype.card (M_code : Set (Matrix (Fin t) (Fin (2 * t)) F)) := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card] at hM_card
    exact hs.trans_eq hM_card.symm
  let ι_M : Fin (numClasses n) ↪ (M_code : Set (Matrix (Fin t) (Fin (2 * t)) F)) :=
    (Fin.castLEEmb hs_M).trans (Fintype.equivFin _).symm.toEmbedding
  let M : Fin (numClasses n) → Matrix (Fin t) (Fin (2 * t)) F := fun i ↦ (ι_M i).1
  have hM_dist : ∀ i j : Fin (numClasses n), i ≠ j → t ≤ (M i - M j).rank := fun i j hij ↦ by
    have hne : M i ≠ M j := fun h ↦ hij (ι_M.injective (Subtype.ext h))
    exact (isLinearMRDCode_iff.mp hM_code).2 (M i - M j)
      (M_code.sub_mem (ι_M i).2 (ι_M j).2) (sub_ne_zero.mpr hne)
  obtain ⟨N_code, hN_code⟩ := exists_isLinearMRDCode F t t t (by omega) (le_min le_rfl le_rfl)
  have hN_card : (N_code : Set (Matrix (Fin t) (Fin t) F)).ncard = Fintype.card F ^ t := by
    have hr := hN_code.isRankMetricCode.1
    rw [mrdBound_of_le le_rfl (by omega), show t + 1 - t = 1 by omega, mul_one] at hr
    exact hr
  have hc_N : (classCIndices (Fintype.card F) t).card ≤
      Fintype.card (N_code : Set (Matrix (Fin t) (Fin t) F)) := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card] at hN_card
    exact (card_classCIndices_le_pow (Fintype.card F) t hq2 ht2).trans_eq hN_card.symm
  let eqC := (Finset.equivFin (classCIndices (Fintype.card F) t))
  let ι_N : Fin (classCIndices (Fintype.card F) t).card ↪
      (N_code : Set (Matrix (Fin t) (Fin t) F)) :=
    (Fin.castLEEmb hc_N).trans (Fintype.equivFin _).symm.toEmbedding
  let N : Fin 8 → Matrix (Fin t) (Fin t) F := fun m ↦
    if hm : m ∈ classCIndices (Fintype.card F) t then (ι_N (eqC ⟨m, hm⟩)).1 else 0
  have hN_dist : ∀ m₁ ∈ classCIndices (Fintype.card F) t,
      ∀ m₂ ∈ classCIndices (Fintype.card F) t, m₁ ≠ m₂ → t ≤ (N m₁ - N m₂).rank := by
    intro m₁ hm₁ m₂ hm₂ hm_ne
    have hmem₁ : N m₁ ∈ N_code := by dsimp [N]; simp only [hm₁, ↓reduceDIte]; exact (ι_N _).2
    have hmem₂ : N m₂ ∈ N_code := by dsimp [N]; simp only [hm₂, ↓reduceDIte]; exact (ι_N _).2
    have hne : N m₁ ≠ N m₂ := fun h ↦ by
      dsimp [N] at h; simp only [hm₁, hm₂, ↓reduceDIte] at h
      have heq := eqC.injective (ι_N.injective (Subtype.ext h))
      exact hm_ne (congrArg Subtype.val heq)
    exact (isLinearMRDCode_iff.mp hN_code).2 (N m₁ - N m₂)
      (N_code.sub_mem hmem₁ hmem₂) (sub_ne_zero.mpr hne)
  have hB_pair : ∀ (i j : Fin n), i < j →
      ∃ C : Submodule F (Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F),
        IsFDRMC F (residualDiagramOfVecB n t (pairVec i j))
          (dimB n t (Fintype.card F) i.val j.val) (2 * t) C := by
    intro i j hij
    exact exists_isFDRMC_residualDiagramOfVecB F hn ht ht2 (pairVec_mem_weightTwoVectors hij.ne)
      hij rfl
  choose D_B_pair hD_B_pair using hB_pair
  have h_ord_pair : ∀ v : Fin n → Fin 2, v ∈ weightTwoVectors n →
      ∃ a b : Fin n, a < b ∧ v = pairVec a b := fun v hv ↦ by
    obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.mp (mem_weightTwoVectors_iff.mp hv)
    have hmem : ∀ a b : Fin n, pivotFinset v = {a, b} → v = pairVec a b := fun a b h ↦
      binVec_ext_of_pivotFinset (h.trans (pivotFinset_pairVec a b).symm)
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨x, y, hlt, hmem x y hset⟩
    · exact ⟨y, x, hgt, hmem y x (hset.trans (Finset.pair_comm x y))⟩
  have h_pair_inj : ∀ {a₁ b₁ a₂ b₂ : Fin n}, a₁ < b₁ → a₂ < b₂ →
      pairVec a₁ b₁ = pairVec a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ h₁ h₂ heq
    have hp : ({a₁, b₁} : Finset (Fin n)) = {a₂, b₂} := by
      rw [← pivotFinset_pairVec a₁ b₁, ← pivotFinset_pairVec a₂ b₂, heq]
    have ha₁ : a₁ = a₂ ∨ a₁ = b₂ := by simpa using (Finset.ext_iff.mp hp a₁).mp (by simp)
    have hb₁ : b₁ = a₂ ∨ b₁ = b₂ := by simpa using (Finset.ext_iff.mp hp b₁).mp (by simp)
    rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
    · exact (h₁.ne rfl).elim
    · exact ⟨rfl, rfl⟩
    · exfalso; exact (h₁.trans h₂).ne rfl
    · exact (h₁.ne rfl).elim
  let D_B : (Fin n → Fin 2) → Set (Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F) := fun v ↦
    if hv : v ∈ weightTwoVectors n then
      let a := Classical.choose (h_ord_pair v hv)
      let ha := Classical.choose_spec (h_ord_pair v hv)
      let b := Classical.choose ha
      let hb := Classical.choose_spec ha
      (D_B_pair a b hb.1 : Set _)
    else ∅
  have hD_B_sub : ∀ v ∈ weightTwoVectors n,
      D_B v ⊆ ((residualDiagramOfVecB n t v).matrixSpace F : Set _) := by
    intro v hv
    dsimp [D_B]; simp only [hv, ↓reduceDIte]
    set a := Classical.choose (h_ord_pair v hv)
    set ha := Classical.choose_spec (h_ord_pair v hv)
    set b := Classical.choose ha
    set hb := Classical.choose_spec ha
    have hsub := (isFDRMC_iff.mp (hD_B_pair a b hb.1)).1
    exact fun x hx ↦ hb.2 ▸ hsub hx
  have hD_B_dist : ∀ v ∈ weightTwoVectors n, ∀ R₁ ∈ D_B v, ∀ R₂ ∈ D_B v,
      R₁ ≠ R₂ → 2 * t ≤ rankDist R₁ R₂ := by
    intro v hv R₁ hR₁ R₂ hR₂ hne
    dsimp [D_B] at hR₁ hR₂; simp only [hv, ↓reduceDIte] at hR₁ hR₂
    set a := Classical.choose (h_ord_pair v hv)
    set ha := Classical.choose_spec (h_ord_pair v hv)
    set b := Classical.choose ha
    set hb := Classical.choose_spec ha
    exact (isFDRMC_iff.mp (hD_B_pair a b hb.1)).2.2 (R₁ - R₂)
      ((D_B_pair a b hb.1).sub_mem hR₁ hR₂) (sub_ne_zero.mpr hne)
  have hD_B_card : ∀ (i j : Fin n), i < j →
      (D_B (pairVec i j)).ncard = Fintype.card F ^ dimB n t (Fintype.card F) i.val j.val := by
    intro i j hij
    have hv := pairVec_mem_weightTwoVectors hij.ne
    dsimp [D_B]; simp only [hv, ↓reduceDIte]
    set a := Classical.choose (h_ord_pair (pairVec i j) hv)
    set ha := Classical.choose_spec (h_ord_pair (pairVec i j) hv)
    set b := Classical.choose ha
    set hb := Classical.choose_spec ha
    have hab : a = i ∧ b = j := h_pair_inj hb.1 hij hb.2.symm
    exact (hD_B_pair a b hb.1).2.isRankMetricCode.1.trans (by rw [hab.1, hab.2])
  choose D_C_submod hD_C_raw using fun m : Fin 8 ↦
    exists_isFDRMC_residualDiagramC F (n := n) (t := t) hn ht ht2 m
  let D_C : Fin 8 → Set (Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F) := fun m ↦
    (D_C_submod m : Set _)
  have hD_C_sub : ∀ m ∈ classCIndices (Fintype.card F) t,
      D_C m ⊆ ((residualDiagramC n t m).matrixSpace F : Set _) := fun m _ ↦
    (isFDRMC_iff.mp (hD_C_raw m)).1
  have hD_C_dist : ∀ m ∈ classCIndices (Fintype.card F) t, ∀ R₁ ∈ D_C m, ∀ R₂ ∈ D_C m,
      R₁ ≠ R₂ → 2 * t ≤ rankDist R₁ R₂ := fun m _ R₁ hR₁ R₂ hR₂ hne ↦
    (isFDRMC_iff.mp (hD_C_raw m)).2.2 (R₁ - R₂)
      ((D_C_submod m).sub_mem hR₁ hR₂) (sub_ne_zero.mpr hne)
  have hD_C_card : ∀ m ∈ classCIndices (Fintype.card F) t,
      (D_C m).ncard = Fintype.card F ^ dimC n t (Fintype.card F) m := fun m _ ↦
    (hD_C_raw m).2.isRankMetricCode.1
  have hT31 := theorem3_1_constructedCodeD (F := F) (n := n) (t := t)
    (D_B := D_B) (D_C := D_C) (by omega) ht ht2 (Fintype.card F) hD_A hP hM_dist
    hD_B_sub hD_B_dist hN_dist hD_C_sub hD_C_dist
  have hcard_A : (codeA (F := F) (n := n) (t := t) (D_A : Set _)).ncard =
      Fintype.card F ^ (n * t * (t + 1)) := by
    have hl := liftedCode_of_isLinearMRDCode (F := F) (n := (n + 3) * t) (k := 3 * t)
      (δ := 2 * t) (by rw [Nat.add_mul]; have := Nat.mul_le_mul_right t (by omega : 3 ≤ n); omega)
      (by omega) hD_A
    have hexp : ((n + 3) * t - 3 * t) * (3 * t + 1 - 2 * t) = n * t * (t + 1) := by
      rw [hcols_A, show 3 * t + 1 - 2 * t = t + 1 by omega]
    exact hl.2.2.trans (congrArg (Fintype.card F ^ ·) hexp)
  have hcard_B : (codeB t P M D_B).ncard = cardBFormula n t (Fintype.card F) :=
    ncard_codeB_eq hn ht ht2 hP M D_B hD_B_sub hD_B_card
  have hcard_C : (codeC n t (Fintype.card F) N D_C).ncard =
      cardCFormula n t (Fintype.card F) :=
    ncard_codeC_eq hn ht ht2 N D_C hD_C_sub hD_C_card
  refine ⟨constructedCodeD n t (Fintype.card F) (D_A : Set _) P M D_B N D_C,
    hT31.1, hT31.2.1, hT31.2.2.1, ?_, ?_⟩
  · rw [hT31.2.2.2, hcard_A, hcard_B, hcard_C]
  · rintro U ((hA | hB) | hC)
    · rcases hA with ⟨A, _, rfl⟩
      exact Or.inl (identifyingVec_liftSubspace_eq_idVecA A)
    · rw [codeB_def_local] at hB
      simp only [Set.mem_iUnion, mem_echelonLiftedCode_iff, Set.mem_image] at hB
      rcases hB with ⟨i, v, hv, _, ⟨R, hR, rfl⟩, rfl⟩
      have hv2 := hP.subset i hv
      exact Or.inr (Or.inl ⟨v, hv2, identifyingVec_echelonLift _
        (combineQuasiPendingMatrix_mem_matrixSpace_idVecB hv2 (M i) (hD_B_sub v hv2 hR))⟩)
    · rw [codeC_def_local] at hC
      simp only [Set.mem_iUnion, mem_echelonLiftedCode_iff, Set.mem_image] at hC
      rcases hC with ⟨m, hm, _, ⟨R, hR, rfl⟩, rfl⟩
      exact Or.inr (Or.inr ⟨m, hm, identifyingVec_echelonLift _
        (combineQuasiPendingMatrix_mem_matrixSpace_idVecC (by omega) ht ht2 m (N m)
          (hD_C_sub m hm hR))⟩)

private lemma sum_shift_eq_ge6 (n t q : ℕ) (hn : 6 ≤ n) :
    (∑ i ∈ Finset.range (n - 4), ∑ j ∈ Finset.Ico (i + 1) n,
        q ^ ((n - i - 2) * t + (n - 1 - j) * t ^ 2)) =
      ∑ i ∈ Finset.Ico 1 (n - 3), ∑ j ∈ Finset.Ico (i + 1) (n + 1),
        q ^ ((n - i - 1) * t + (n - j) * t ^ 2) := by
  refine Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun i' hi' ↦ ?_) (fun i hi ↦ ?_)
  · rw [Finset.mem_range] at hi; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · rw [Finset.mem_Ico] at hi'; exact ⟨i' - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun j' hj' ↦ ?_) (fun j hj ↦ ?_)
    · rw [Finset.mem_Ico] at hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · rw [Finset.mem_Ico] at hj'; exact ⟨j' - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_range] at hi; rw [Finset.mem_Ico] at hj
      have h1 : n - (i + 1) - 1 = n - i - 2 := by omega
      have h2 : n - (j + 1) = n - 1 - j := by omega
      rw [h1, h2]

private lemma sum_shift_eq_ge6_t2 (n q : ℕ) (hn : 6 ≤ n) :
    (∑ i ∈ Finset.range (n - 4), ∑ j ∈ Finset.Ico (i + 1) n,
        q ^ ((n - i - 2) * 2 + (n - 1 - j) * 2 ^ 2)) =
      ∑ i ∈ Finset.Ico 1 (n - 3), ∑ j ∈ Finset.Ico (i + 1) (n + 1),
        q ^ (2 * (3 * n - i - 1 - 2 * j)) := by
  rw [sum_shift_eq_ge6 n 2 q hn]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hi hj
  congr 1; omega

private lemma sum_shift_eq_eq5 (t q : ℕ) :
    (∑ j ∈ Finset.Ico 1 5, q ^ (3 * t + (4 - j) * t ^ 2)) =
      ∑ j ∈ Finset.Ico 2 6, q ^ (3 * t + (5 - j) * t ^ 2) := by
  refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun j' hj' ↦ ?_) (fun j hj ↦ ?_)
  · rw [Finset.mem_Ico] at hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · rw [Finset.mem_Ico] at hj'; exact ⟨j' - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · rw [Finset.mem_Ico] at hj
    have h1 : 5 - (j + 1) = 4 - j := by omega
    rw [h1]

/-- **Theorem 3.2(1)**: lower bound on $\overline{A}_q((n+3)t, 4t, 3t)$ for
every $n \ge 6$, even $t \ge 2$, and finite field $F$ with $|F|^{2t} \ge s$, where $s = n - 1$ for
even $n$ and $s = n$ for odd $n$. -/
theorem maxLMRDCodeCard_ge_of_ge_six (F : Type*) [Field F] [Finite F]
    {n t : ℕ} (hn : 6 ≤ n) (ht : Even t) (ht2 : 2 ≤ t)
    (hs : let _ : Fintype F := Fintype.ofFinite F; numClasses n ≤ Fintype.card F ^ (2 * t)) :
    let _ : Fintype F := Fintype.ofFinite F
    mainBoundGeSix n t (Fintype.card F) ≤ maxLMRDCodeCard F ((n + 3) * t) (4 * t) (3 * t) := by
  let _ : Fintype F := Fintype.ofFinite F
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card.nat_succ_le
  obtain ⟨D_code, hdim, hdist, hlmrd, hcard, _⟩ :=
    exists_constructedCodeD_witness F (by omega) ht ht2 hs
  have hdiv2 : 4 * t / 2 = 2 * t := by omega
  have hle := le_maxLMRDCodeCard hdim hdist (hdiv2 ▸ hlmrd)
  rw [hcard] at hle
  refine le_trans (le_of_eq ?_) hle
  set q := Fintype.card F
  by_cases ht_eq : t = 2
  · subst ht_eq
    by_cases hq3 : 3 ≤ q
    · rw [mainBoundGeSix, cardBFormula_def_local, cardCFormula_def_local]
      simp only [hn, ↓reduceIte, hq3]
      rw [sum_shift_eq_ge6_t2 n q hn, show n * 2 * (2 + 1) = 6 * n by ring,
        show 2 * 2 ^ 2 + 2 * 2 = 12 by decide, show 2 ^ 2 + 2 * 2 = 8 by decide,
        show 2 * 2 = 4 by decide]; ring
    · rw [mainBoundGeSix, cardBFormula_def_local, cardCFormula_def_local]
      simp only [hn, ↓reduceIte, hq3]
      rw [sum_shift_eq_ge6_t2 n q hn, show n * 2 * (2 + 1) = 6 * n by ring,
        show 2 * 2 ^ 2 + 2 * 2 = 12 by decide, show 2 ^ 2 + 2 * 2 = 8 by decide,
        show 2 * 2 = 4 by decide]; ring
  · rw [mainBoundGeSix, cardBFormula_def_local, cardCFormula_def_local]
    simp only [hn, ht_eq, ↓reduceIte]
    rw [sum_shift_eq_ge6 n t q hn]; ring

/-- **Theorem 3.2(2)**: lower bound on $\overline{A}_q(8t, 4t, 3t)$ for $n = 5$,
even $t \ge 2$, and finite field $F$ with $|F|^{2t} \ge 5$ (automatic whenever $t \ge 2$). -/
theorem maxLMRDCodeCard_ge_of_eq_five (F : Type*) [Field F] [Finite F]
    {t : ℕ} (ht : Even t) (ht2 : 2 ≤ t)
    (hs : let _ : Fintype F := Fintype.ofFinite F; 5 ≤ Fintype.card F ^ (2 * t)) :
    let _ : Fintype F := Fintype.ofFinite F
    mainBoundEqFive t (Fintype.card F) ≤ maxLMRDCodeCard F (8 * t) (4 * t) (3 * t) := by
  let _ : Fintype F := Fintype.ofFinite F
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card.nat_succ_le
  have hs' : numClasses 5 ≤ Fintype.card F ^ (2 * t) := by
    have hnot : ¬ Even 5 := by decide
    rwa [numClasses_def_local, ite_eq_right (fun h ↦ absurd h hnot)]
  obtain ⟨D_code, hdim, hdist, hlmrd, hcard, _⟩ :=
    exists_constructedCodeD_witness F (n := 5) (t := t) le_rfl ht ht2 hs'
  have hdiv2 : 4 * t / 2 = 2 * t := by omega
  have hle := le_maxLMRDCodeCard hdim hdist (hdiv2 ▸ hlmrd)
  rw [hcard] at hle
  refine le_trans (le_of_eq ?_) hle
  set q := Fintype.card F
  by_cases ht_eq : t = 2
  · subst ht_eq
    by_cases hq3 : 3 ≤ q
    · rw [mainBoundEqFive, cardBFormula_def_local, cardCFormula_def_local]
      simp only [show ¬ 6 ≤ 5 by omega, ↓reduceIte, hq3]
      rw [show 5 * 2 * (2 + 1) = 30 by decide]; ring
    · rw [mainBoundEqFive, cardBFormula_def_local, cardCFormula_def_local]
      simp only [show ¬ 6 ≤ 5 by omega, ↓reduceIte, hq3]
      rw [show 5 * 2 * (2 + 1) = 30 by decide]; ring
  · by_cases hq4 : 4 ≤ q
    · rw [mainBoundEqFive, cardBFormula_def_local, cardCFormula_def_local]
      simp only [show ¬ 6 ≤ 5 by omega, ht_eq, ↓reduceIte, hq4]
      rw [sum_shift_eq_eq5 t q]; ring
    · rw [mainBoundEqFive, cardBFormula_def_local, cardCFormula_def_local]
      simp only [show ¬ 6 ≤ 5 by omega, ht_eq, ↓reduceIte, hq4]
      rw [sum_shift_eq_eq5 t q]; ring

end Papers.arxiv_2510_27071
