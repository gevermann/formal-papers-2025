module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Tomáš Peitl, "Better Extension
   Variables in DQBF via Independence", arXiv:2505.20069, https://arxiv.org/abs/2505.20069.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20069.QRATTruePrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Corollary 7 (`mainlncs.tex:2107`): True-QBF QRAT P-Simulation via Sequent Calculus `G`

This module simulates `QRATE` (`g_step_qrate`) and `QRATU` (`g_step_qratuAdd`) in the sequent
calculus **G**, assembles the full p-simulation `G_psim_qrat_true`, derives soundness of true-QBF
QRAT (`qratTrue_sound`), and combines `G_psim_qrat_true` with Theorem 4 (`indExtFrege_psim_G_true`)
to prove the true-QBF half of **Corollary 7 (`indExtFrege_psim_qrat_true`, `mainlncs.tex:2107`)**.

## Main results

- `Papers.arxiv_2505_20069.G_psim_qrat_true`: **G** p-simulates true-QBF QRAT.
- `Papers.arxiv_2505_20069.qratTrue_sound`: soundness of `QRATTrueProof` (via `G_sound`).
- `Papers.arxiv_2505_20069.indExtFrege_psim_qrat_true`: true-QBF half of **Corollary 7
  (`mainlncs.tex:2107`)**.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

/-! ### 1. Simulation of `qrate` and `qratuAdd` in **G** -/

private theorem disjoint_freeVars_foldr_and {Fs : List (QBF ℕ)} {S : Finset ℕ}
    (h : ∀ F ∈ Fs, Disjoint F.freeVars S) :
    Disjoint (Fs.foldr QBF.and .top).freeVars S := by
  induction Fs with
  | nil => simp
  | cons F rest ih =>
    simp only [List.foldr_cons, QBF.freeVars_and, Finset.disjoint_union_left]
    exact ⟨h F List.mem_cons_self, ih fun G hG => h G (List.mem_cons_of_mem _ hG)⟩

private theorem qratTrueProofBounded_init_bound {P₀ P : PrenexPrefix ℕ} {φ₀ φ : CNF ℕ} {s W : ℕ}
    (h : QRATTrueProofBounded P₀ φ₀ W P φ s) : cnfSize φ₀ + P₀.binders.length ≤ W := by
  induction h with
  | init hW => exact hW
  | add _ _ _ ih => exact ih
  | ate _ _ _ ih => exact ih
  | qrate _ _ _ _ _ ih => exact ih
  | qratuAdd _ _ _ _ _ _ ih => exact ih
  | shrinkPrefix _ _ _ ih => exact ih

/-- Helper: wrap a **G** derivation `([prenexToQBF [(q, x)] A], [prenexToQBF [(q, x)] B])` across
`bs₁ ++ (q, x) :: (bs_b ++ bs₂)` using `g_block_move` and `g_lift_prefix_ctx`. -/
private theorem g_wrap_block_prefix {bs₁ bs_b : List (Bool × ℕ)} {q : Bool} {x : ℕ}
    {A B : QBF ℕ} {π : List (GSequent ℕ)}
    (hp : GProof π) (hm : ([prenexToQBF [(q, x)] A], [prenexToQBF [(q, x)] B]) ∈ π)
    (hpol : ∀ p ∈ bs_b, p.1 = q)
    (hnd : ((bs₁ ++ (q, x) :: bs_b).map Prod.snd).Nodup)
    (hdisjA : Disjoint ((bs₁ ++ (q, x) :: bs_b).map Prod.snd).toFinset (qbfBoundVars A))
    (hdisjB : Disjoint ((bs₁ ++ (q, x) :: bs_b).map Prod.snd).toFinset (qbfBoundVars B)) :
    ∃ π', GProof π' ∧
      ([prenexToQBF (bs₁ ++ (q, x) :: bs_b) A], [prenexToQBF (bs₁ ++ (q, x) :: bs_b) B]) ∈ π' ∧
      gProofSize π' ≤ gProofSize π +
        96 * (bs₁.length + bs_b.length + 2) ^ 2 *
          (bs₁.length + bs_b.length + A.size + B.size + 8) := by
  have hnd_app := List.nodup_append.1 (by simpa [List.map_append] using hnd)
  have hnd_bs₁ : (bs₁.map Prod.snd).Nodup := hnd_app.1
  have hnd_xb : (((q, x) :: bs_b).map Prod.snd).Nodup := hnd_app.2.1
  have hnd_b : (bs_b.map Prod.snd).Nodup := (List.nodup_cons.1 hnd_xb).2
  simp only [List.map_append, List.toFinset_append, Finset.disjoint_union_left] at hdisjA hdisjB
  have hdisj_b_AB : Disjoint (bs_b.map Prod.snd).toFinset
      (qbfBoundVars (prenexToQBF [(q, x)] A) ∪ qbfBoundVars (prenexToQBF [(q, x)] B)) := by
    refine Finset.disjoint_left.2 fun w hwb hwu => ?_
    have hwx : w ≠ x := fun h => (List.nodup_cons.1 hnd_xb).1 (h ▸ List.mem_toFinset.1 hwb)
    simp only [Finset.mem_union, qbfBoundVars_prenexToQBF, List.map_cons, List.map_nil,
      List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty,
      or_false] at hwu
    rcases hwu with (h | hA) | (h | hB)
    · exact hwx h
    · exact Finset.disjoint_left.1 hdisjA.2 (by simp [List.mem_toFinset.1 hwb]) hA
    · exact hwx h
    · exact Finset.disjoint_left.1 hdisjB.2 (by simp [List.mem_toFinset.1 hwb]) hB
  obtain ⟨πL, hpL, hmL, hszL⟩ :=
    g_lift_prefix_ctx bs_b hp hm hnd_b hdisj_b_AB (by simp) (by simp)
  rw [← prenexToQBF_append, ← prenexToQBF_append] at hmL
  obtain ⟨⟨πf, hpf, hmf, hszf⟩, _⟩ := g_block_move q x bs_b A hpol hnd_xb hdisjA.2
  obtain ⟨_, ⟨πb, hpb, hmb, hszb⟩⟩ := g_block_move q x bs_b B hpol hnd_xb hdisjB.2
  have happ1 : GProof (πf ++ πL) := hpL.append hpf
  let πc1 : List (GSequent ℕ) :=
    ([prenexToQBF ((q, x) :: bs_b) A], [prenexToQBF (bs_b ++ [(q, x)]) B]) :: (πf ++ πL)
  have hcut1 : GProof πc1 := by
    have hc := happ1.cut (Γ := [prenexToQBF ((q, x) :: bs_b) A]) (Λ := []) (Ψ := [])
      (Δ := [prenexToQBF (bs_b ++ [(q, x)]) B]) (A := prenexToQBF (bs_b ++ [(q, x)]) A)
      (List.mem_append_left _ hmf) (List.mem_append_right _ hmL)
    simpa only [List.append_nil, List.nil_append] using hc
  have happ2 : GProof (πc1 ++ πb) := hpb.append hcut1
  let πc2 : List (GSequent ℕ) :=
    ([prenexToQBF ((q, x) :: bs_b) A], [prenexToQBF ((q, x) :: bs_b) B]) :: (πc1 ++ πb)
  have hcut2 : GProof πc2 := by
    have hc := happ2.cut (Γ := [prenexToQBF ((q, x) :: bs_b) A]) (Λ := []) (Ψ := [])
      (Δ := [prenexToQBF ((q, x) :: bs_b) B]) (A := prenexToQBF (bs_b ++ [(q, x)]) B)
      (List.mem_append_left _ List.mem_cons_self) (List.mem_append_right _ hmb)
    simpa only [List.append_nil, List.nil_append] using hc
  have hdisj_bs₁ : Disjoint (bs₁.map Prod.snd).toFinset
      (qbfBoundVars (prenexToQBF ((q, x) :: bs_b) A) ∪
        qbfBoundVars (prenexToQBF ((q, x) :: bs_b) B)) := by
    refine Finset.disjoint_left.2 fun w hw1 hwu => ?_
    simp only [Finset.mem_union, qbfBoundVars_prenexToQBF] at hwu
    rcases hwu with (h | hA) | (h | hB)
    · exact hnd_app.2.2 w (List.mem_toFinset.1 hw1) w (List.mem_toFinset.1 h) rfl
    · exact Finset.disjoint_left.1 hdisjA.1 hw1 hA
    · exact hnd_app.2.2 w (List.mem_toFinset.1 hw1) w (List.mem_toFinset.1 h) rfl
    · exact Finset.disjoint_left.1 hdisjB.1 hw1 hB
  obtain ⟨πout, hpout, hmout, hszout⟩ :=
    g_lift_prefix_ctx bs₁ hcut2 List.mem_cons_self hnd_bs₁ hdisj_bs₁ (by simp) (by simp)
  rw [← prenexToQBF_append, ← prenexToQBF_append] at hmout
  refine ⟨πout, hpout, hmout, ?_⟩
  have hApp1 : gProofSize (πf ++ πL) ≤ gProofSize πf + gProofSize πL := by
    have := gProofSize_append_qt πL πf; omega
  have hApp2 : gProofSize (πc1 ++ πb) ≤ gProofSize πc1 + gProofSize πb := by
    have := gProofSize_append_qt πb πc1; omega
  have hsz_cut2 : gProofSize πc2 ≤ gProofSize πf + gProofSize πL + gProofSize πb +
      2 * (bs_b.length + A.size + bs_b.length + B.size + 6) := by
    dsimp only [πc2]
    rw [gProofSize_cons_qt]
    refine (Nat.add_le_add_left hApp2 _).trans ?_
    dsimp only [πc1]
    rw [gProofSize_cons_qt]
    simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      qbfSize_prenexToQBF, List.length_cons, List.length_append, List.length_nil]
    omega
  simp only [qbfSize_prenexToQBF, List.length_cons, List.length_nil, List.map_nil,
    List.sum_nil] at hszL hszout
  generalize gProofSize πc2 = n_c2 at hsz_cut2 hszout
  clear hApp1 hApp2 hcut1 happ1 hcut2 happ2 πc1 πc2
  set L := bs₁.length + bs_b.length + 2
  set S := bs₁.length + bs_b.length + A.size + B.size + 8
  have hL1 : 1 ≤ L := by omega
  have hL2 : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right L hL1
  have hS1 : S ≤ L * S := Nat.le_mul_of_pos_left S hL1
  have h1 : gProofSize πf ≤ 32 * L * S :=
    hszf.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 32 (by omega)) (by omega))
  have h2 : gProofSize πb ≤ 32 * L * S :=
    hszb.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 32 (by omega)) (by omega))
  have h3 : 4 * bs_b.length * (bs_b.length + (0 + 1 + A.size) + (0 + 1 + B.size) + 0 + 0 + 4) ≤
      8 * L * S :=
    (Nat.mul_le_mul (by omega : 4 * bs_b.length ≤ 4 * L)
      (by omega : bs_b.length + (0 + 1 + A.size) + (0 + 1 + B.size) + 0 + 0 + 4 ≤ 2 * S)).trans
      (le_of_eq (by ring))
  have h4 : 4 * bs₁.length *
      (bs₁.length + (bs_b.length + 1 + A.size) + (bs_b.length + 1 + B.size) + 0 + 0 + 4) ≤
      8 * L * S :=
    (Nat.mul_le_mul (by omega : 4 * bs₁.length ≤ 4 * L)
      (by omega : bs₁.length + (bs_b.length + 1 + A.size) + (bs_b.length + 1 + B.size) + 0 + 0 + 4 ≤
        2 * S)).trans (le_of_eq (by ring))
  have h5 : 2 * (bs_b.length + A.size + bs_b.length + B.size + 6) ≤ 4 * L * S :=
    ((by omega : 2 * (bs_b.length + A.size + bs_b.length + B.size + 6) ≤ 4 * S).trans
      (Nat.mul_le_mul_left 4 hS1)).trans (le_of_eq (by ring))
  have h6 : 84 * L * S ≤ 96 * L ^ 2 * S :=
    Nat.mul_le_mul_right S (Nat.mul_le_mul (by omega) hL2)
  have hsum : 32 * L * S + 32 * L * S + 8 * L * S + 8 * L * S + 4 * L * S = 84 * L * S := by ring
  omega

/-- Step `qrate` in **G**: `([prenexToQBF P.binders (cnfToQBF (φ.erase C))],
[prenexToQBF P.binders (cnfToQBF φ)])` in `O((W + 1)^6)` size. -/
private theorem g_step_qrate {P : PrenexPrefix ℕ} {φ : CNF ℕ} {C : Clause ℕ} {l : Literal ℕ}
    {W : ℕ} (hW : cnfSize φ + P.binders.length ≤ W)
    (hφV : ∀ D ∈ φ, ∀ k ∈ D, k.1 ∈ P.toDQBFPrefix.allVars)
    (hC : C ∈ φ) (hlC : l ∈ C) (hlE : (true, l.1) ∈ P.binders)
    (hUP : ∀ D ∈ φ.erase C, l.negate ∈ D →
      UPRefutes (C.map (fun k => [k.negate]) ++
        (outerClauseQBF P l D).map (fun k => [k.negate]) ++ φ.erase C)) :
    ∃ π : List (GSequent ℕ), GProof π ∧
      ([prenexToQBF P.binders (cnfToQBF (φ.erase C))], [prenexToQBF P.binders (cnfToQBF φ)]) ∈ π ∧
      gProofSize π ≤ 400000 * (W + 1) ^ 6 := by
  set x := l.1
  set b := l.2
  set φ' := φ.erase C
  have hφ'sz : cnfSize φ' ≤ W := (cnfSize_erase_le_qt φ C).trans (by omega)
  have hClen : C.length ≤ W := (clause_length_le_cnfSize hC).trans (by omega)
  obtain ⟨bs₁, bs_e, bs₂, hsplit, hpol_e, hbs₂_hd⟩ := prenex_split_block true x P.binders hlE
  have hsplit_assoc : P.binders = (bs₁ ++ (true, x) :: bs_e) ++ bs₂ := by
    rw [hsplit]; simp [List.append_assoc]
  have hPnd : ((bs₁ ++ (true, x) :: bs_e).map Prod.snd ++ bs₂.map Prod.snd).Nodup := by
    rw [← List.map_append, ← hsplit_assoc]; exact P.nodup
  have hnd_top := List.nodup_append.1 hPnd
  have hnd_b₂ : (bs₂.map Prod.snd).Nodup := hnd_top.2.1
  have hx_not_b₂ : x ∉ bs₂.map Prod.snd := fun h =>
    hnd_top.2.2 x (by simp) x h rfl
  -- Use `O := outerClauseDQBFExist P.toDQBFPrefix l` (superset of `outerClauseQBF P l`, exposed!).
  let O := outerClauseDQBFExist P.toDQBFPrefix l
  set Ds := φ'.filter (fun D => decide (l.negate ∈ D))
  set OFs := Ds.map (fun D => clauseToQBF (O D))
  set Bf := OFs.foldr QBF.and .top
  set B := if b then QBF.or (.var x) Bf else QBF.and (.var x) (.not Bf)
  -- Show every literal `k ∈ O D` has `k.1 ≠ x` and `k.1 ∉ bs₂.map Prod.snd`.
  have hO_vars : ∀ D ∈ φ', ∀ k ∈ O D, k.1 ≠ x ∧ k.1 ∉ bs₂.map Prod.snd := by
    intro D _ k hk
    obtain ⟨hdep, _, hne⟩ := outerClauseDQBFExist_dep_subset P.toDQBFPrefix l D hk
    refine ⟨hne, fun hkb₂ => ?_⟩
    rcases hbs₂_hd with rfl | ⟨u, bs₂', hbs₂_eq⟩
    · simp at hkb₂
    · have hsplit' : P.binders = (bs₁ ++ (true, x) :: bs_e) ++ (false, u) :: bs₂' :=
        hbs₂_eq ▸ hsplit_assoc
      have hPnd' : ((bs₁ ++ (true, x) :: bs_e).map Prod.snd ++
          ((false, u) :: bs₂').map Prod.snd).Nodup := by
        rw [← List.map_append, ← hsplit']; exact P.nodup
      have hnd_top' := List.nodup_append.1 hPnd'
      have hnd_u : u ∉ ((bs₁ ++ (true, x) :: bs_e).map Prod.snd) := fun hu =>
        hnd_top'.2.2 u hu u List.mem_cons_self rfl
      have hPnd_orig : (bs₁.map Prod.snd ++ ((true, x) :: (bs_e ++ bs₂)).map Prod.snd).Nodup := by
        rw [← List.map_append, ← hsplit]; exact P.nodup
      have hnd_orig := List.nodup_append.1 hPnd_orig
      have hx_bs1 : x ∉ bs₁.map Prod.snd := fun hx1 =>
        hnd_orig.2.2 x hx1 x List.mem_cons_self rfl
      rw [hbs₂_eq, List.mem_map] at hkb₂
      obtain ⟨⟨qk, w⟩, hwk, hwk_eq⟩ := hkb₂
      dsimp only at hwk_eq
      rw [← hwk_eq] at hdep
      cases qk
      · have hwU : w ∈ P.toDQBFPrefix.univVars :=
          (P.mem_univVars_iff w).2 (hsplit' ▸ List.mem_append_right _ hwk)
        have hwDx : w ∈ P.toDQBFPrefix.deps x :=
          hdep (by rw [P.toDQBFPrefix.depSet_univ hwU]; exact Finset.mem_singleton_self w)
        rw [prenex_mem_deps_iff P hlE] at hwDx
        obtain ⟨cs₁, cs₂, hsp2, hw1⟩ := hwDx
        have hPnd2 : (cs₁.map Prod.snd ++ ((true, x) :: cs₂).map Prod.snd).Nodup := by
          rw [← List.map_append, ← hsp2]; exact P.nodup
        have hnd' := List.nodup_append.1 hPnd2
        have hcs1_eq : cs₁ = bs₁ := list_append_split_unique (hsp2.symm.trans hsplit)
          (fun hx1 => hnd'.2.2 x hx1 x List.mem_cons_self rfl) hx_bs1
        exact hnd_top'.2.2 w
          (List.mem_map.2 ⟨(false, w), List.mem_append_left _ (hcs1_eq ▸ hw1), rfl⟩) w
          (List.mem_map.2 ⟨(false, w), hwk, rfl⟩) rfl
      · have hwk' : (true, w) ∈ bs₂' := by
          rcases List.mem_cons.1 hwk with h | h
          · cases h
          · exact h
        have hwE : (true, w) ∈ P.binders :=
          hsplit' ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hwk')
        have huDw : u ∈ P.toDQBFPrefix.deps w := by
          rw [prenex_mem_deps_iff P hwE]
          obtain ⟨ds₁, ds₂, hdsp⟩ := List.append_of_mem hwk'
          exact ⟨(bs₁ ++ (true, x) :: bs_e) ++ (false, u) :: ds₁, ds₂,
            by rw [hsplit', hdsp]; simp [List.append_assoc], by simp⟩
        have huDx : u ∈ P.toDQBFPrefix.deps x :=
          hdep (by rw [P.toDQBFPrefix.depSet_exist ((P.mem_existVars_iff w).2 hwE)]; exact huDw)
        rw [prenex_mem_deps_iff P hlE] at huDx
        obtain ⟨cs₁, cs₂, hsp2, hu1⟩ := huDx
        have hPnd2 : (cs₁.map Prod.snd ++ ((true, x) :: cs₂).map Prod.snd).Nodup := by
          rw [← List.map_append, ← hsp2]; exact P.nodup
        have hnd' := List.nodup_append.1 hPnd2
        have hcs1_eq : cs₁ = bs₁ := list_append_split_unique (hsp2.symm.trans hsplit)
          (fun hx1 => hnd'.2.2 x hx1 x List.mem_cons_self rfl) hx_bs1
        exact hnd_u (List.mem_map.2 ⟨(false, u), List.mem_append_left _ (hcs1_eq ▸ hu1), rfl⟩)
  have hBf_qf : qbfBoundVars Bf = ∅ :=
    qbfBoundVars_foldr_and OFs fun F hF => by
      obtain ⟨D, _, rfl⟩ := List.mem_map.1 hF; exact qbfBoundVars_clauseToQBF _
  have hB_qf : qbfBoundVars B = ∅ := by dsimp only [B]; cases b <;> simp [hBf_qf]
  have hBf_disj_b₂ : Disjoint Bf.freeVars (bs₂.map Prod.snd).toFinset := by
    refine disjoint_freeVars_foldr_and fun F hF => ?_
    obtain ⟨D, hDDs, rfl⟩ := List.mem_map.1 hF
    refine Finset.disjoint_left.2 fun w hw hwb₂ => ?_
    rw [qbfFreeVars_clauseToQBF, List.mem_toFinset, List.mem_map] at hw
    obtain ⟨k, hkO, rfl⟩ := hw
    exact (hO_vars D (List.mem_filter.1 hDDs).1 k hkO).2 (List.mem_toFinset.1 hwb₂)
  have hB_disj_b₂ : Disjoint B.freeVars (qbfBoundVars (prenexToQBF bs₂ (cnfToQBF φ))) := by
    rw [qbfBoundVars_prenexToQBF, qbfBoundVars_cnfToQBF, Finset.union_empty]
    dsimp only [B]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, QBF.freeVars_and, QBF.freeVars_not,
        QBF.freeVars_var, Finset.disjoint_union_left, Finset.disjoint_singleton_left,
        List.mem_toFinset]
      exact ⟨hx_not_b₂, hBf_disj_b₂⟩
    · simp only [↓reduceIte, QBF.freeVars_or, QBF.freeVars_var, Finset.disjoint_union_left,
        Finset.disjoint_singleton_left, List.mem_toFinset]
      exact ⟨hx_not_b₂, hBf_disj_b₂⟩
  -- Size bounds on `Ds`, `OFs`, `Bf`, `B`.
  have hDs_len : Ds.length ≤ W :=
    (List.length_filter_le _ _).trans ((cnfLength_le_cnfSize_qt φ').trans hφ'sz)
  have hOFs_sum : (OFs.map QBF.size).sum ≤ 4 * W := by
    have h1 : ∀ xs : CNF ℕ, ((xs.map (fun D => clauseToQBF (O D))).map QBF.size).sum ≤
        4 * cnfSize xs := by
      intro xs; induction xs with
      | nil => simp [cnfSize_eq_sum]
      | cons D rs ihr =>
        have hlenO : (O D).length ≤ D.length := List.length_filter_le _ _
        have := qbfSize_clauseToQBF_le (O D)
        simp only [List.map_cons, List.sum_cons, cnfSize_eq_sum] at ihr ⊢; omega
    have h2 : cnfSize Ds ≤ cnfSize φ' := by
      have : ∀ xs : CNF ℕ, cnfSize (xs.filter (fun D => decide (l.negate ∈ D))) ≤ cnfSize xs := by
        intro xs; induction xs with
        | nil => simp [cnfSize_eq_sum]
        | cons D rs ihr =>
          simp only [List.filter_cons]; split_ifs <;>
            simp only [cnfSize_eq_sum, List.map_cons, List.sum_cons] at ihr ⊢ <;> omega
      exact this φ'
    exact (h1 Ds).trans (by omega)
  have hBf_sz : Bf.size ≤ 5 * W + 1 := by
    have := qbfSize_foldr_and_le OFs; rw [List.length_map] at this; dsimp only [Bf]; omega
  have hB_sz : B.size ≤ 5 * W + 4 := by dsimp only [B]; cases b <;> simp [QBF.size] <;> omega
  have hW1 : 1 ≤ W + 1 := Nat.succ_pos W
  have hS_sum : ((φ.map (fun K => qbfSubst x B (clauseToQBF K))).map QBF.size).sum ≤
      4 * (W + 1) * (5 * W + 4) := by
    have h1 : ∀ xs : CNF ℕ,
        ((xs.map (fun K => qbfSubst x B (clauseToQBF K))).map QBF.size).sum ≤
          4 * cnfSize xs * B.size := by
      intro xs; induction xs with
      | nil => simp [cnfSize_eq_sum]
      | cons K rs ihr =>
        have hszK : (qbfSubst x B (clauseToQBF K)).size ≤ (3 * K.length + 1) * B.size :=
          (qbfSize_subst_le x B (clauseToQBF K)).trans
            (Nat.mul_le_mul_right _ (qbfSize_clauseToQBF_le K))
        simp only [List.map_cons, List.sum_cons, cnfSize_eq_sum] at ihr ⊢
        have hK1 : (3 * K.length + 1) * B.size ≤ 4 * (K.length + 1) * B.size :=
          Nat.mul_le_mul_right _ (by omega)
        have hmul : 4 * (K.length + 1 + (rs.map (fun c => c.length + 1)).sum) * B.size =
            4 * (K.length + 1) * B.size + 4 * (rs.map (fun c => c.length + 1)).sum * B.size := by
          ring
        omega
    exact (h1 φ).trans (Nat.mul_le_mul (by omega) hB_sz)
  -- Quantifier-free Branch 1: `([Bf, cnfToQBF φ'], [qbfSubst x B (cnfToQBF φ)])`.
  have hbranch1_each : ∀ F ∈ φ.map (fun K => qbfSubst x B (clauseToQBF K)),
      ∃ π : List (GSequent ℕ), GProof π ∧ ([Bf, cnfToQBF φ'], [F]) ∈ π ∧
        gProofSize π ≤ 4096 * (W + 1) ^ 4 := by
    intro F hF
    obtain ⟨K, hKφ, rfl⟩ := List.mem_map.1 hF
    have hKlen : K.length ≤ W := (clause_length_le_cnfSize hKφ).trans (by omega)
    have hszφ' := qbfSize_cnfToQBF_le φ'
    have hszSK : (qbfSubst x B (clauseToQBF K)).size ≤ 24 * (W + 1) ^ 2 := by
      have h1 := (qbfSize_subst_le x B (clauseToQBF K)).trans
        (Nat.mul_le_mul ((qbfSize_clauseToQBF_le K).trans (by omega : 3 * K.length + 1 ≤ 3 * W + 1))
          hB_sz)
      have h2 := Nat.mul_le_mul (by omega : 3 * W + 1 ≤ 4 * (W + 1))
        (by omega : 5 * W + 4 ≤ 6 * (W + 1))
      have h3 : 4 * (W + 1) * (6 * (W + 1)) = 24 * (W + 1) ^ 2 := by ring
      omega
    have hlin4 : W + 1 ≤ (W + 1) ^ 4 := by
      have h1 : W + 1 ≤ (W + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hW1
      have h2 : (W + 1) ^ 2 ≤ (W + 1) ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
      exact h1.trans (h2.trans (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1))
    have hsq4 : (W + 1) ^ 2 ≤ (W + 1) ^ 4 := by
      have h2 : (W + 1) ^ 2 ≤ (W + 1) ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
      exact h2.trans (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1)
    have hcub4 : (W + 1) ^ 3 ≤ (W + 1) ^ 4 := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
    by_cases hlK : l ∈ K
    · have hBf_l : ∃ π₁ : List (GSequent ℕ), GProof π₁ ∧
          ([Bf], [qbfSubst x B (litToQBF l)]) ∈ π₁ ∧ gProofSize π₁ ≤ 16 * (Bf.size + 4) := by
        cases hb : b
        · have h1 : GProof (([.not Bf, Bf], []) :: ([Bf], [Bf]) :: []) :=
            (GProof.nil.id Bf).negL List.mem_cons_self
          have h2 : GProof (([.and (.var x) (.not Bf), Bf], []) :: _) := h1.andL1 List.mem_cons_self
          have h3 : GProof (([Bf], [.not (.and (.var x) (.not Bf))]) :: _) :=
            h2.negR List.mem_cons_self
          refine ⟨_, h3, ?_, ?_⟩
          · have : l = (x, false) := Prod.ext rfl hb
            simp [B, this, hb, litToQBF_eq_ite]
          · simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil,
            List.sum_cons,
              List.sum_nil, QBF.size]; omega
        · have h1 : GProof (([Bf], [.or (.var x) Bf]) :: ([Bf], [Bf]) :: []) :=
            (GProof.nil.id Bf).orR1 List.mem_cons_self
          refine ⟨_, h1, ?_, ?_⟩
          · have : l = (x, true) := Prod.ext rfl hb
            simp [B, this, hb, litToQBF_eq_ite]
          · simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil,
            List.sum_cons,
              List.sum_nil, QBF.size]; omega
      obtain ⟨π₁, hp₁, hm₁, hsz₁⟩ := hBf_l
      obtain ⟨π₂, hp₂, hm₂, hsz₂⟩ := g_lit_in_subst_clause x B K hlK
      have happ := hp₂.append hp₁
      have h1 : GProof (([Bf], [qbfSubst x B (clauseToQBF K)]) :: (π₁ ++ π₂)) := by
        have hc := happ.cut (Γ := [Bf]) (Λ := []) (Ψ := []) (Δ := [qbfSubst x B (clauseToQBF K)])
          (A := qbfSubst x B (litToQBF l))
          (List.mem_append_left _ hm₁) (List.mem_append_right _ hm₂)
        simpa only [List.append_nil, List.nil_append] using hc
      have h2 : GProof (([Bf, cnfToQBF φ'], [qbfSubst x B (clauseToQBF K)]) ::
          ([Bf], [qbfSubst x B (clauseToQBF K)]) :: (π₁ ++ π₂)) :=
        h1.subL List.mem_cons_self (fun A hA => by
          rw [List.mem_singleton.1 hA]; exact List.mem_cons_self)
      refine ⟨_, h2, List.mem_cons_self, ?_⟩
      have hApp : gProofSize (π₁ ++ π₂) ≤ gProofSize π₁ + gProofSize π₂ := by
        have := gProofSize_append_qt π₂ π₁; omega
      have hsz₂' : gProofSize π₂ ≤ 96 * (W + 1) ^ 3 := by
        have hKsq : (K.length + 1) ^ 2 ≤ (W + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hB6 : B.size + 2 ≤ 6 * (W + 1) := by omega
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hKsq) hB6
        have : 16 * (W + 1) ^ 2 * (6 * (W + 1)) = 96 * (W + 1) ^ 3 := by ring
        omega
      rw [gProofSize_cons_qt, gProofSize_cons_qt]
      simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    · have hKneC : K ≠ C := fun h => hlK (h ▸ hlC)
      have hKφ' : K ∈ φ' := (List.mem_erase_of_ne hKneC).2 hKφ
      by_cases hlnK : l.negate ∈ K
      · have hKDs : K ∈ Ds := List.mem_filter.2 ⟨hKφ', decide_eq_true hlnK⟩
        obtain ⟨π₁, hp₁, hm₁, hsz₁⟩ := g_proj_and_list OFs (List.mem_map.2 ⟨K, hKDs, rfl⟩)
        obtain ⟨π₂, hp₂, hm₂, hsz₂⟩ := g_clause_weaken_subst x B
          (fun k hk => outerClauseDQBFExist_subset P.toDQBFPrefix l K hk)
          (fun k hk => (hO_vars K hKφ' k hk).1)
        have happ := hp₂.append hp₁
        have h1 : GProof (([Bf], [qbfSubst x B (clauseToQBF K)]) :: (π₁ ++ π₂)) := by
          have hc := happ.cut (Γ := [Bf]) (Λ := []) (Ψ := [])
            (Δ := [qbfSubst x B (clauseToQBF K)]) (A := clauseToQBF (O K))
            (List.mem_append_left _ hm₁) (List.mem_append_right _ hm₂)
          simpa only [List.append_nil, List.nil_append] using hc
        have h2 : GProof (([Bf, cnfToQBF φ'], [qbfSubst x B (clauseToQBF K)]) ::
            ([Bf], [qbfSubst x B (clauseToQBF K)]) :: (π₁ ++ π₂)) :=
          h1.subL List.mem_cons_self (fun A hA => by
            rw [List.mem_singleton.1 hA]; exact List.mem_cons_self)
        refine ⟨_, h2, List.mem_cons_self, ?_⟩
        have hApp : gProofSize (π₁ ++ π₂) ≤ gProofSize π₁ + gProofSize π₂ := by
          have := gProofSize_append_qt π₂ π₁; omega
        rw [gProofSize_cons_qt, gProofSize_cons_qt]
        have hlenO : (O K).length ≤ K.length := List.length_filter_le _ _
        have hsz₂' : gProofSize π₂ ≤ 1536 * (W + 1) ^ 4 := by
          change gProofSize π₂ ≤ 32 * ((O K).length + K.length + 1) ^ 3 * (B.size + 2) at hsz₂
          have hcub : ((O K).length + K.length + 1) ^ 3 ≤ (2 * (W + 1)) ^ 3 :=
            Nat.pow_le_pow_left (by omega) 3
          have hB6 : B.size + 2 ≤ 6 * (W + 1) := by omega
          have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 32 hcub) hB6
          have : 32 * (2 * (W + 1)) ^ 3 * (6 * (W + 1)) = 1536 * (W + 1) ^ 4 := by ring
          omega
        have hsz₁' : gProofSize π₁ ≤ 16 * (W + 1) ^ 2 := by
          rw [List.length_map] at hsz₁
          have hmul := Nat.mul_le_mul (by omega : 4 * (Ds.length + 1) ≤ 4 * (W + 1))
            (by omega : (OFs.map QBF.size).sum + 2 ≤ 4 * (W + 1))
          have : 4 * (W + 1) * (4 * (W + 1)) = 16 * (W + 1) ^ 2 := by ring
          omega
        simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      · have hx_not_K : ∀ k ∈ K, k.1 ≠ x := by
          intro k hk hkx
          rcases k with ⟨kv, kb⟩; rcases l with ⟨lv, lb⟩
          simp only [x] at hkx; subst hkx
          cases kb <;> cases lb <;> first | exact hlK hk | exact hlnK hk
        have hsubK : qbfSubst x B (clauseToQBF K) = clauseToQBF K := by
          refine qbfSubst_of_notMem_freeVars ?_
          rw [qbfFreeVars_clauseToQBF, List.mem_toFinset, List.mem_map]
          rintro ⟨k, hk, hkx⟩; exact hx_not_K k hk hkx
        obtain ⟨π₁, hp₁, hm₁, hsz₁⟩ := g_proj_cnf φ' hKφ'
        have h2 : GProof (([Bf, cnfToQBF φ'], [clauseToQBF K]) :: π₁) :=
          hp₁.subL hm₁ (fun A hA => by
            rw [List.mem_singleton.1 hA]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        refine ⟨_, h2, by rw [hsubK]; exact List.mem_cons_self, ?_⟩
        rw [gProofSize_cons_qt]
        have hszK := qbfSize_clauseToQBF_le K
        have hsz₁' : gProofSize π₁ ≤ 32 * (W + 1) ^ 2 :=
          hsz₁.trans (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (by omega) 2))
        simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
  obtain ⟨πb1, hpb1, hmb1, hszb1⟩ :=
    g_andR_list (Γ := [Bf, cnfToQBF φ']) (Ψ := []) (φ.map (fun K => qbfSubst x B (clauseToQBF K)))
      (4096 * (W + 1) ^ 4) (Nat.mul_pos (by omega) (Nat.pow_pos hW1)) hbranch1_each
  rw [← qbfSubst_cnfToQBF] at hmb1
  -- Quantifier-free Branch 2: `([cnfToQBF φ'], [qbfSubst x B (cnfToQBF φ), Bf])`.
  obtain ⟨πC, hpC, hmC, hszC⟩ := g_qrat_up_bf (φ' := φ') (Ds := Ds) (C := C) (O := O) (W := W)
    hφ'sz hClen hDs_len fun D hDDs => by
      obtain ⟨hDφ', hlnD⟩ := List.mem_filter.1 hDDs
      simp only [decide_eq_true_eq] at hlnD
      have hDφ : D ∈ φ := List.mem_of_mem_erase hDφ'
      refine ⟨(clause_length_le_cnfSize hDφ).trans (by omega), List.length_filter_le _ _,
        (hUP D hDφ' hlnD).mono fun E hE => ?_⟩
      simp only [List.mem_append, List.mem_map] at hE ⊢
      rcases hE with (h1 | ⟨k, hk, rfl⟩) | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr ⟨k, outerClauseQBF_subset_dqbfExist P l D hlE (hφV D hDφ) hk, rfl⟩)
      · exact Or.inr h3
  have hbranch2_each : ∀ F ∈ φ.map (fun K => qbfSubst x B (clauseToQBF K)),
      ∃ π : List (GSequent ℕ), GProof π ∧ ([cnfToQBF φ'], [F, Bf]) ∈ π ∧
        gProofSize π ≤ 220000 * (W + 1) ^ 5 := by
    intro F hF
    obtain ⟨K, hKφ, rfl⟩ := List.mem_map.1 hF
    have hKlen : K.length ≤ W := (clause_length_le_cnfSize hKφ).trans (by omega)
    obtain ⟨πs, hps, hms, hszs⟩ := g_clause_to_subst_or_flip x b Bf K
    have hszφ' := qbfSize_cnfToQBF_le φ'
    have hszSK : (qbfSubst x B (clauseToQBF K)).size ≤ 24 * (W + 1) ^ 2 := by
      have h1 := (qbfSize_subst_le x B (clauseToQBF K)).trans
        (Nat.mul_le_mul ((qbfSize_clauseToQBF_le K).trans (by omega : 3 * K.length + 1 ≤ 3 * W + 1))
          hB_sz)
      have h2 := Nat.mul_le_mul (by omega : 3 * W + 1 ≤ 4 * (W + 1))
        (by omega : 5 * W + 4 ≤ 6 * (W + 1))
      have h3 : 4 * (W + 1) * (6 * (W + 1)) = 24 * (W + 1) ^ 2 := by ring
      omega
    have hpow35 : (W + 1) ^ 3 ≤ (W + 1) ^ 5 := by
      have h1 : (W + 1) ^ 3 ≤ (W + 1) ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
      exact h1.trans (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1)
    have hpow25 : (W + 1) ^ 2 ≤ (W + 1) ^ 5 :=
      (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1 : (W + 1) ^ 2 ≤ (W + 1) ^ 3).trans
        hpow35
    have hlin5 : W + 1 ≤ (W + 1) ^ 5 :=
      (by rw [sq]; exact Nat.le_mul_of_pos_right _ hW1 : W + 1 ≤ (W + 1) ^ 2).trans hpow25
    have hszs' : gProofSize πs ≤ 288 * (W + 1) ^ 3 := by
      have hKsq : (K.length + 1) ^ 2 ≤ (W + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hBf6 : Bf.size + 4 ≤ 6 * (W + 1) := by omega
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 48 hKsq) hBf6
      have : 48 * (W + 1) ^ 2 * (6 * (W + 1)) = 288 * (W + 1) ^ 3 := by ring
      omega
    by_cases hKC : K = C
    · subst hKC
      have happ := hps.append hpC
      have h1 : GProof (([cnfToQBF φ'], [Bf, qbfSubst x B (clauseToQBF K), Bf]) ::
          (πC ++ πs)) := by
        have hc := happ.cut (Γ := [cnfToQBF φ']) (Λ := []) (Ψ := [Bf])
          (Δ := [qbfSubst x B (clauseToQBF K), Bf]) (A := clauseToQBF K)
          (List.mem_append_left _ hmC) (List.mem_append_right _ hms)
        simpa only [List.append_nil, List.singleton_append] using hc
      have h2 : GProof (([cnfToQBF φ'], [qbfSubst x B (clauseToQBF K), Bf]) ::
          ([cnfToQBF φ'], [Bf, qbfSubst x B (clauseToQBF K), Bf]) :: (πC ++ πs)) :=
        h1.subR List.mem_cons_self (fun A hA => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢
          rcases hA with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact Or.inr rfl)
      refine ⟨_, h2, List.mem_cons_self, ?_⟩
      have hApp : gProofSize (πC ++ πs) ≤ gProofSize πC + gProofSize πs := by
        have := gProofSize_append_qt πs πC; omega
      rw [gProofSize_cons_qt, gProofSize_cons_qt]
      simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    · have hKφ' : K ∈ φ' := (List.mem_erase_of_ne hKC).2 hKφ
      obtain ⟨πp, hpp, hmp, hszp⟩ := g_proj_cnf φ' hKφ'
      have happ := hps.append hpp
      have h1 : GProof (([cnfToQBF φ'], [qbfSubst x B (clauseToQBF K), Bf]) :: (πp ++ πs)) := by
        have hc := happ.cut (Γ := [cnfToQBF φ']) (Λ := []) (Ψ := [])
          (Δ := [qbfSubst x B (clauseToQBF K), Bf]) (A := clauseToQBF K)
          (List.mem_append_left _ hmp) (List.mem_append_right _ hms)
        simpa only [List.append_nil, List.nil_append] using hc
      refine ⟨_, h1, List.mem_cons_self, ?_⟩
      have hApp : gProofSize (πp ++ πs) ≤ gProofSize πp + gProofSize πs := by
        have := gProofSize_append_qt πs πp; omega
      have hszp' : gProofSize πp ≤ 32 * (W + 1) ^ 2 :=
        hszp.trans (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (by omega) 2))
      rw [gProofSize_cons_qt]
      simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
  obtain ⟨πb2, hpb2, hmb2, hszb2⟩ :=
    g_andR_list (Γ := [cnfToQBF φ']) (Ψ := [Bf]) (φ.map (fun K => qbfSubst x B (clauseToQBF K)))
      (220000 * (W + 1) ^ 5) (Nat.mul_pos (by omega) (Nat.pow_pos hW1)) hbranch2_each
  rw [← qbfSubst_cnfToQBF] at hmb2
  -- Cut `πb2` and `πb1` on `Bf` to derive QF `([cnfToQBF φ'], [qbfSubst x B (cnfToQBF φ)])`.
  let πsw2 : List (GSequent ℕ) := ([cnfToQBF φ'], [Bf, qbfSubst x B (cnfToQBF φ)]) :: πb2
  have hsw2 : GProof πsw2 :=
    hpb2.subR hmb2 (fun A hA => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.symm)
  have happ_qf : GProof (πsw2 ++ πb1) := hpb1.append hsw2
  have hcut_qf : GProof (([cnfToQBF φ', cnfToQBF φ'],
      [qbfSubst x B (cnfToQBF φ), qbfSubst x B (cnfToQBF φ)]) :: (πsw2 ++ πb1)) :=
    happ_qf.cut (List.mem_append_left _ List.mem_cons_self) (List.mem_append_right _ hmb1)
  have hqf1 : GProof (([cnfToQBF φ'], [qbfSubst x B (cnfToQBF φ), qbfSubst x B (cnfToQBF φ)]) ::
      ([cnfToQBF φ', cnfToQBF φ'],
        [qbfSubst x B (cnfToQBF φ), qbfSubst x B (cnfToQBF φ)]) :: (πsw2 ++ πb1)) :=
    hcut_qf.subL List.mem_cons_self (fun A hA => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.elim id id)
  have hqf2 : GProof (([cnfToQBF φ'], [qbfSubst x B (cnfToQBF φ)]) ::
      ([cnfToQBF φ'], [qbfSubst x B (cnfToQBF φ), qbfSubst x B (cnfToQBF φ)]) ::
      ([cnfToQBF φ', cnfToQBF φ'],
        [qbfSubst x B (cnfToQBF φ), qbfSubst x B (cnfToQBF φ)]) :: (πsw2 ++ πb1)) :=
    hqf1.subR List.mem_cons_self (fun A hA => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.elim id id)
  -- Lift through `bs₂`, apply `exR` (`B`) and `exL` (`x`), then wrap across `bs₁ ++ (true, x)`.
  have hdisj_b₂_qf : Disjoint (bs₂.map Prod.snd).toFinset
      (qbfBoundVars (cnfToQBF φ') ∪ qbfBoundVars (qbfSubst x B (cnfToQBF φ))) := by
    rw [qbfBoundVars_cnfToQBF,
      qbfBoundVars_subst_qf x B (cnfToQBF φ) hB_qf (qbfBoundVars_cnfToQBF φ)]
    simp
  obtain ⟨πl2, hpl2, hml2, hszl2⟩ :=
    g_lift_prefix_ctx bs₂ hqf2 List.mem_cons_self hnd_b₂ hdisj_b₂_qf (by simp) (by simp)
  rw [← qbfSubst_prenexToQBF_of_notMem bs₂ x B (cnfToQBF φ) hx_not_b₂] at hml2
  have hx_not_b_φ : x ∉ qbfBoundVars (prenexToQBF bs₂ (cnfToQBF φ)) := by
    simp [qbfBoundVars_prenexToQBF, qbfBoundVars_cnfToQBF, hx_not_b₂]
  have hx_not_b_φ' : x ∉ qbfBoundVars (prenexToQBF bs₂ (cnfToQBF φ')) := by
    simp [qbfBoundVars_prenexToQBF, qbfBoundVars_cnfToQBF, hx_not_b₂]
  have hexR : GProof (([prenexToQBF bs₂ (cnfToQBF φ')],
      [.ex x (prenexToQBF bs₂ (cnfToQBF φ))]) :: πl2) :=
    hpl2.exR hml2 hB_disj_b₂ hx_not_b_φ
  have hexL : GProof (([.ex x (prenexToQBF bs₂ (cnfToQBF φ'))],
      [.ex x (prenexToQBF bs₂ (cnfToQBF φ))]) ::
      ([prenexToQBF bs₂ (cnfToQBF φ')], [.ex x (prenexToQBF bs₂ (cnfToQBF φ))]) :: πl2) :=
    hexR.exL (by rw [qbfSubst_var_self]; exact List.mem_cons_self) hx_not_b_φ' hx_not_b_φ' (by simp)
      (fun F hF => by rw [List.mem_singleton.1 hF]; simp [QBF.freeVars_ex])
      (by simp [QBF.freeVars_ex])
  have hdisj_topA : Disjoint ((bs₁ ++ (true, x) :: bs_e).map Prod.snd).toFinset
      (qbfBoundVars (prenexToQBF bs₂ (cnfToQBF φ'))) := by
    rw [qbfBoundVars_prenexToQBF, qbfBoundVars_cnfToQBF, Finset.union_empty]
    refine Finset.disjoint_left.2 fun w hw1 hw2 =>
      hnd_top.2.2 w (List.mem_toFinset.1 hw1) w (List.mem_toFinset.1 hw2) rfl
  have hdisj_topB : Disjoint ((bs₁ ++ (true, x) :: bs_e).map Prod.snd).toFinset
      (qbfBoundVars (prenexToQBF bs₂ (cnfToQBF φ))) := by
    rw [qbfBoundVars_prenexToQBF, qbfBoundVars_cnfToQBF, Finset.union_empty]
    refine Finset.disjoint_left.2 fun w hw1 hw2 =>
      hnd_top.2.2 w (List.mem_toFinset.1 hw1) w (List.mem_toFinset.1 hw2) rfl
  obtain ⟨πout, hpout, hmout, hszout⟩ :=
    g_wrap_block_prefix hexL List.mem_cons_self hpol_e hnd_top.1 hdisj_topA hdisj_topB
  rw [← prenexToQBF_append, ← prenexToQBF_append, ← hsplit_assoc] at hmout
  refine ⟨πout, hpout, hmout, ?_⟩
  have hφlen : φ.length ≤ W := (cnfLength_le_cnfSize_qt φ).trans (by omega)
  have hlen_sum : bs₁.length + bs_e.length + bs₂.length + 1 = P.binders.length := by
    have := congrArg List.length hsplit_assoc
    simp only [List.length_append, List.length_cons] at this; omega
  have hszφ := qbfSize_cnfToQBF_le φ
  have hszφ' := qbfSize_cnfToQBF_le φ'
  have hszSφ : (qbfSubst x B (cnfToQBF φ)).size ≤ (4 * W + 1) * (5 * W + 4) :=
    (qbfSize_subst_le x B (cnfToQBF φ)).trans (Nat.mul_le_mul (by omega) hB_sz)
  have hpow5 : (W + 1) ^ 5 ≤ (W + 1) ^ 6 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
  have hpow4 : (W + 1) ^ 4 ≤ (W + 1) ^ 6 :=
    (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1 : (W + 1) ^ 4 ≤ (W + 1) ^ 5).trans hpow5
  have hpow3 : (W + 1) ^ 3 ≤ (W + 1) ^ 6 :=
    (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1 : (W + 1) ^ 3 ≤ (W + 1) ^ 4).trans hpow4
  have hpow2 : (W + 1) ^ 2 ≤ (W + 1) ^ 6 :=
    (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1 : (W + 1) ^ 2 ≤ (W + 1) ^ 3).trans hpow3
  have hsq4 : (W + 1) ^ 2 ≤ (W + 1) ^ 4 := by
    have ha : (W + 1) ^ 2 ≤ (W + 1) ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
    exact ha.trans (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1)
  have hsq5 : (W + 1) ^ 2 ≤ (W + 1) ^ 5 :=
    hsq4.trans (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1)
  have hlin2 : W + 1 ≤ (W + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hW1
  have hS_sq : 4 * (W + 1) * (5 * W + 4) ≤ 24 * (W + 1) ^ 2 := by
    have h1 := Nat.mul_le_mul_left (4 * (W + 1)) (by omega : 5 * W + 4 ≤ 6 * (W + 1))
    have h2 : 4 * (W + 1) * (6 * (W + 1)) = 24 * (W + 1) ^ 2 := by ring
    omega
  have hszb1' : gProofSize πb1 ≤ 8192 * (W + 1) ^ 5 := by
    refine hszb1.trans ?_
    have h1 : (φ.map (fun K => qbfSubst x B (clauseToQBF K))).length + 1 ≤ W + 1 := by
      rw [List.length_map]; omega
    have h2 : 4096 * (W + 1) ^ 4 + 8 * (([Bf, cnfToQBF φ'].map QBF.size).sum +
        (([] : List (QBF ℕ)).map QBF.size).sum +
        ((φ.map (fun K => qbfSubst x B (clauseToQBF K))).map QBF.size).sum + 4) ≤
        8192 * (W + 1) ^ 4 := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    have h3 := Nat.mul_le_mul h1 h2
    have : (W + 1) * (8192 * (W + 1) ^ 4) = 8192 * (W + 1) ^ 5 := by ring
    omega
  have hszb2' : gProofSize πb2 ≤ 250000 * (W + 1) ^ 6 := by
    refine hszb2.trans ?_
    have h1 : (φ.map (fun K => qbfSubst x B (clauseToQBF K))).length + 1 ≤ W + 1 := by
      rw [List.length_map]; omega
    have h2 : 220000 * (W + 1) ^ 5 + 8 * (([cnfToQBF φ'].map QBF.size).sum +
        ([Bf].map QBF.size).sum +
        ((φ.map (fun K => qbfSubst x B (clauseToQBF K))).map QBF.size).sum + 4) ≤
        250000 * (W + 1) ^ 5 := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    have h3 := Nat.mul_le_mul h1 h2
    have : (W + 1) * (250000 * (W + 1) ^ 5) = 250000 * (W + 1) ^ 6 := by ring
    omega
  have hszsw2 : gProofSize πsw2 ≤ gProofSize πb2 + (cnfToQBF φ').size + Bf.size +
      (qbfSubst x B (cnfToQBF φ)).size + 1 := by
    dsimp only [πsw2]
    rw [gProofSize_cons_qt]
    simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have hApp_qf : gProofSize (πsw2 ++ πb1) ≤ gProofSize πsw2 + gProofSize πb1 := by
    have := gProofSize_append_qt πb1 πsw2; omega
  rw [gProofSize_cons_qt, gProofSize_cons_qt] at hszout
  rw [gProofSize_cons_qt, gProofSize_cons_qt, gProofSize_cons_qt] at hszl2
  simp only [gSequentSize_eq_sum, qbfSize_prenexToQBF, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, QBF.size] at hszout hszl2
  have hcub : (bs₁.length + bs_e.length + 2) ^ 2 *
      (bs₁.length + bs_e.length + (bs₂.length + (cnfToQBF φ').size) +
        (bs₂.length + (cnfToQBF φ).size) + 8) ≤ 64 * (W + 1) ^ 3 := by
    have h1 : (bs₁.length + bs_e.length + 2) ^ 2 ≤ (2 * (W + 1)) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h2 : bs₁.length + bs_e.length + (bs₂.length + (cnfToQBF φ').size) +
        (bs₂.length + (cnfToQBF φ).size) + 8 ≤ 16 * (W + 1) := by omega
    have h3 := Nat.mul_le_mul h1 h2
    have : (2 * (W + 1)) ^ 2 * (16 * (W + 1)) = 64 * (W + 1) ^ 3 := by ring
    omega
  have hcub96 : 96 * (bs₁.length + bs_e.length + 2) ^ 2 *
      (bs₁.length + bs_e.length + (bs₂.length + (cnfToQBF φ').size) +
        (bs₂.length + (cnfToQBF φ).size) + 8) ≤ 96 * (64 * (W + 1) ^ 3) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 96 hcub
  have hSφ_sq : (qbfSubst x B (cnfToQBF φ)).size ≤ 30 * (W + 1) ^ 2 := by
    have h1 := Nat.mul_le_mul (by omega : 4 * W + 1 ≤ 5 * (W + 1))
      (by omega : 5 * W + 4 ≤ 6 * (W + 1))
    have h2 : 5 * (W + 1) * (6 * (W + 1)) = 30 * (W + 1) ^ 2 := by ring
    omega
  have hquad : bs₂.length * (bs₂.length + (cnfToQBF φ').size + (qbfSubst x B (cnfToQBF φ)).size +
      0 + 0 + 4) ≤ 40 * (W + 1) ^ 3 := by
    have h1 : bs₂.length ≤ W + 1 := by omega
    have h2 : bs₂.length + (cnfToQBF φ').size + (qbfSubst x B (cnfToQBF φ)).size + 0 + 0 + 4 ≤
        40 * (W + 1) ^ 2 := by omega
    have h3 := Nat.mul_le_mul h1 h2
    have : (W + 1) * (40 * (W + 1) ^ 2) = 40 * (W + 1) ^ 3 := by ring
    omega
  have hquad4 : 4 * bs₂.length * (bs₂.length + (cnfToQBF φ').size +
      (qbfSubst x B (cnfToQBF φ)).size + 0 + 0 + 4) ≤ 4 * (40 * (W + 1) ^ 3) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 hquad
  omega

/-- Step `qratuAdd` in **G**: `([prenexToQBF P.binders (cnfToQBF ((u :: C) :: φ.erase C))],
[prenexToQBF P.binders (cnfToQBF φ)])` in `O((W + 1)^6)` size. -/
private theorem g_step_qratuAdd {P : PrenexPrefix ℕ} {φ : CNF ℕ} {C : Clause ℕ} {u : Literal ℕ}
    {W : ℕ} (hW : cnfSize φ + P.binders.length ≤ W)
    (hW' : cnfSize ((u :: C) :: φ.erase C) + P.binders.length ≤ W)
    (hφV : ∀ D ∈ φ, ∀ k ∈ D, k.1 ∈ P.toDQBFPrefix.allVars)
    (hC : C ∈ φ) (huU : (false, u.1) ∈ P.binders) (hnoNeg : u.negate ∉ C)
    (hUP : ∀ D ∈ φ.erase C, u.negate ∈ D →
      UPRefutes (C.map (fun k => [k.negate]) ++
        (outerClauseQBF P u D).map (fun k => [k.negate]) ++ φ.erase C)) :
    ∃ π : List (GSequent ℕ), GProof π ∧
      ([prenexToQBF P.binders (cnfToQBF ((u :: C) :: φ.erase C))],
        [prenexToQBF P.binders (cnfToQBF φ)]) ∈ π ∧
      gProofSize π ≤ 400000 * (W + 1) ^ 6 := by
  set v := u.1
  set φ' := φ.erase C
  set ψ := (u :: C) :: φ'
  have hφ'sz : cnfSize φ' ≤ W := (cnfSize_erase_le_qt φ C).trans (by omega)
  have hClen : C.length ≤ W := (clause_length_le_cnfSize hC).trans (by omega)
  obtain ⟨bs₁, bs_u, bs₂, hsplit, hpol_u, hbs₂_hd⟩ := prenex_split_block false v P.binders huU
  have hsplit_assoc : P.binders = (bs₁ ++ (false, v) :: bs_u) ++ bs₂ := by
    rw [hsplit]; simp [List.append_assoc]
  have hPnd : ((bs₁ ++ (false, v) :: bs_u).map Prod.snd ++ bs₂.map Prod.snd).Nodup := by
    rw [← List.map_append, ← hsplit_assoc]; exact P.nodup
  have hnd_top := List.nodup_append.1 hPnd
  have hnd_b₂ : (bs₂.map Prod.snd).Nodup := hnd_top.2.1
  have hv_not_b₂ : v ∉ bs₂.map Prod.snd := fun h => hnd_top.2.2 v (by simp) v h rfl
  let O := outerClauseDQBFUniv P.toDQBFPrefix u
  set Ds := φ'.filter (fun D => decide (u.negate ∈ D))
  set OFs := Ds.map (fun D => clauseToQBF (O D))
  set Bf := OFs.foldr QBF.and .top
  set Bc : QBF ℕ := if u.2 then .bot else .top
  -- Show every `k ∈ O D` has `k.1 ≠ v` and `k.1 ∉ bs₂.map Prod.snd`.
  have hO_vars : ∀ D ∈ φ', ∀ k ∈ O D, k.1 ≠ v ∧ k.1 ∉ bs₂.map Prod.snd := by
    intro D _ k hk
    obtain ⟨hdep, _⟩ := outerClauseDQBFUniv_dep_subset P.toDQBFPrefix u D hk
    have hv_ne : k.1 ≠ v := by
      intro heq
      have hvU : v ∈ P.toDQBFPrefix.univVars := (P.mem_univVars_iff v).2 huU
      have hvT : v ∈ outerUnivSet P.toDQBFPrefix v :=
        hdep (by rw [heq, P.toDQBFPrefix.depSet_univ hvU]; exact Finset.mem_singleton_self v)
      exact (Finset.mem_filter.1 hvT).2.1 rfl
    refine ⟨hv_ne, fun hkb₂ => ?_⟩
    rcases hbs₂_hd with rfl | ⟨x₀, bs₂', hbs₂_eq⟩
    · simp at hkb₂
    · have hsplit' : P.binders = (bs₁ ++ (false, v) :: bs_u) ++ (true, x₀) :: bs₂' :=
        hbs₂_eq ▸ hsplit_assoc
      have hx₀E : (true, x₀) ∈ P.binders := hsplit' ▸ List.mem_append_right _ List.mem_cons_self
      have hx₀_dep : x₀ ∈ depExistVars P.toDQBFPrefix v := by
        refine Finset.mem_filter.2 ⟨(P.mem_existVars_iff x₀).2 hx₀E, ?_⟩
        rw [prenex_mem_deps_iff P hx₀E]
        exact ⟨bs₁ ++ (false, v) :: bs_u, bs₂', hsplit', by simp⟩
      rw [hbs₂_eq, List.mem_map] at hkb₂
      obtain ⟨⟨qk, w⟩, hwk, hwk_eq⟩ := hkb₂
      dsimp only at hwk_eq
      rw [← hwk_eq] at hdep hv_ne
      cases qk
      · have hwU : w ∈ P.toDQBFPrefix.univVars :=
          (P.mem_univVars_iff w).2 (hsplit' ▸ List.mem_append_right _ hwk)
        have hwT : w ∈ outerUnivSet P.toDQBFPrefix v :=
          hdep (by rw [P.toDQBFPrefix.depSet_univ hwU]; exact Finset.mem_singleton_self w)
        have hwx₀ : w ∈ P.toDQBFPrefix.deps x₀ := (Finset.mem_filter.1 hwT).2.2 x₀ hx₀_dep
        rw [prenex_mem_deps_iff P hx₀E] at hwx₀
        obtain ⟨cs₁, cs₂, hsp2, hw1⟩ := hwx₀
        have hPnd2 : (cs₁.map Prod.snd ++ ((true, x₀) :: cs₂).map Prod.snd).Nodup := by
          rw [← List.map_append, ← hsp2]; exact P.nodup
        have hnd' := List.nodup_append.1 hPnd2
        have hPnd_orig : ((bs₁ ++ (false, v) :: bs_u).map Prod.snd ++
            ((true, x₀) :: bs₂').map Prod.snd).Nodup := by
          rw [← List.map_append, ← hsplit']; exact P.nodup
        have hnd_orig := List.nodup_append.1 hPnd_orig
        have hcs1_eq : cs₁ = bs₁ ++ (false, v) :: bs_u :=
          list_append_split_unique (hsp2.symm.trans hsplit')
            (fun hx1 => hnd'.2.2 x₀ hx1 x₀ List.mem_cons_self rfl)
            (fun hx1 => hnd_orig.2.2 x₀ hx1 x₀ List.mem_cons_self rfl)
        exact hnd_orig.2.2 w (hcs1_eq ▸ List.mem_map.2 ⟨(false, w), hw1, rfl⟩) w
          (List.mem_map.2 ⟨(false, w), hwk, rfl⟩) rfl
      · have hwE : (true, w) ∈ P.binders := hsplit' ▸ List.mem_append_right _ hwk
        have hvDw : v ∈ P.toDQBFPrefix.deps w := by
          rw [prenex_mem_deps_iff P hwE]
          obtain ⟨ds₁, ds₂, hdsp⟩ := List.append_of_mem hwk
          simp only [Bool.not_false] at hdsp
          exact ⟨(bs₁ ++ (false, v) :: bs_u) ++ ds₁, ds₂,
            by rw [hsplit', hdsp]; simp [List.append_assoc], by simp⟩
        have hvT : v ∈ outerUnivSet P.toDQBFPrefix v :=
          hdep (by rw [P.toDQBFPrefix.depSet_exist ((P.mem_existVars_iff w).2 hwE)]; exact hvDw)
        exact (Finset.mem_filter.1 hvT).2.1 rfl
  have hBf_disj_b₂ : Disjoint Bf.freeVars (bs₂.map Prod.snd).toFinset := by
    refine disjoint_freeVars_foldr_and fun F hF => ?_
    obtain ⟨D, hDDs, rfl⟩ := List.mem_map.1 hF
    refine Finset.disjoint_left.2 fun w hw hwb₂ => ?_
    rw [qbfFreeVars_clauseToQBF, List.mem_toFinset, List.mem_map] at hw
    obtain ⟨k, hkO, rfl⟩ := hw
    exact (hO_vars D (List.mem_filter.1 hDDs).1 k hkO).2 (List.mem_toFinset.1 hwb₂)
  have hDs_len : Ds.length ≤ W :=
    (List.length_filter_le _ _).trans ((cnfLength_le_cnfSize_qt φ').trans hφ'sz)
  have hOFs_sum : (OFs.map QBF.size).sum ≤ 4 * W := by
    have h1 : ∀ xs : CNF ℕ, ((xs.map (fun D => clauseToQBF (O D))).map QBF.size).sum ≤
        4 * cnfSize xs := by
      intro xs; induction xs with
      | nil => simp [cnfSize_eq_sum]
      | cons D rs ihr =>
        have hlenO : (O D).length ≤ D.length := List.length_filter_le _ _
        have := qbfSize_clauseToQBF_le (O D)
        simp only [List.map_cons, List.sum_cons, cnfSize_eq_sum] at ihr ⊢; omega
    have h2 : cnfSize Ds ≤ cnfSize φ' := by
      have : ∀ xs : CNF ℕ, cnfSize (xs.filter (fun D => decide (u.negate ∈ D))) ≤ cnfSize xs := by
        intro xs; induction xs with
        | nil => simp [cnfSize_eq_sum]
        | cons D rs ihr =>
          simp only [List.filter_cons]; split_ifs <;>
            simp only [cnfSize_eq_sum, List.map_cons, List.sum_cons] at ihr ⊢ <;> omega
      exact this φ'
    exact (h1 Ds).trans (by omega)
  have hBf_sz : Bf.size ≤ 5 * W + 1 := by
    have := qbfSize_foldr_and_le OFs; rw [List.length_map] at this; dsimp only [Bf]; omega
  have hBc_sz : Bc.size = 1 := by dsimp only [Bc]; cases u.2 <;> rfl
  have hBc_qf : qbfBoundVars Bc = ∅ := by dsimp only [Bc]; cases u.2 <;> rfl
  have hW1 : 1 ≤ W + 1 := Nat.succ_pos W
  have hszφ := qbfSize_cnfToQBF_le φ
  have hszφ' := qbfSize_cnfToQBF_le φ'
  have hszψ := qbfSize_cnfToQBF_le ψ
  have hszSψ : (qbfSubst v Bc (cnfToQBF ψ)).size ≤ 4 * W + 1 :=
    (qbfSize_subst_le v Bc (cnfToQBF ψ)).trans (by rw [hBc_sz, mul_one]; omega)
  have hSψ_sum : ((ψ.map (fun K => qbfSubst v Bc (clauseToQBF K))).map QBF.size).sum ≤ 4 * W := by
    have h1 : ∀ xs : CNF ℕ,
        ((xs.map (fun K => qbfSubst v Bc (clauseToQBF K))).map QBF.size).sum ≤ 4 * cnfSize xs := by
      intro xs; induction xs with
      | nil => simp [cnfSize_eq_sum]
      | cons K rs ihr =>
        have hszK : (qbfSubst v Bc (clauseToQBF K)).size ≤ 3 * K.length + 1 :=
          (qbfSize_subst_le v Bc (clauseToQBF K)).trans
            (by rw [hBc_sz, mul_one]; exact qbfSize_clauseToQBF_le K)
        simp only [List.map_cons, List.sum_cons, cnfSize_eq_sum] at ihr ⊢; omega
    exact (h1 ψ).trans (by omega)
  -- Branch 1 (QF): `([qbfSubst v Bc (cnfToQBF ψ), Bf], [cnfToQBF φ])`.
  have hb1_each : ∀ F ∈ φ.map clauseToQBF,
      ∃ π : List (GSequent ℕ), GProof π ∧ ([qbfSubst v Bc (cnfToQBF ψ), Bf], [F]) ∈ π ∧
        gProofSize π ≤ 1024 * (W + 1) ^ 3 := by
    intro F hF
    obtain ⟨K, hKφ, rfl⟩ := List.mem_map.1 hF
    have hKlen : K.length ≤ W := (clause_length_le_cnfSize hKφ).trans (by omega)
    have hszK := qbfSize_clauseToQBF_le K
    have hlin3 : W + 1 ≤ (W + 1) ^ 3 := by
      have h1 : W + 1 ≤ (W + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hW1
      exact h1.trans (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1)
    have hsq3 : (W + 1) ^ 2 ≤ (W + 1) ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
    by_cases hKC : K = C
    · subst hKC
      have hu_ne_neg : u ≠ u.negate := by
        rcases u with ⟨uv, ub⟩; cases ub <;> simp [Std.Sat.Literal.negate]
      have hnoNeg' : u.negate ∉ u :: K := fun h => by
        rcases List.mem_cons.1 h with h' | h'
        · exact hu_ne_neg h'.symm
        · exact hnoNeg h'
      obtain ⟨πs, hps, hms, hszs⟩ := g_subst_const_clause u (K := u :: K) (K' := K) hnoNeg'
        (fun k hk => (List.mem_cons.1 hk).imp id id)
      have h1 : GProof (([qbfSubst v Bc (cnfToQBF ψ)], [clauseToQBF K]) :: πs) := hps.andL2 hms
      have h2 : GProof (([qbfSubst v Bc (cnfToQBF ψ), Bf], [clauseToQBF K]) ::
          ([qbfSubst v Bc (cnfToQBF ψ)], [clauseToQBF K]) :: πs) :=
        h1.subL List.mem_cons_self (fun A hA => by
          rw [List.mem_singleton.1 hA]; exact List.mem_cons_self)
      refine ⟨_, h2, List.mem_cons_self, ?_⟩
      rw [gProofSize_cons_qt, gProofSize_cons_qt]
      have hszs' : gProofSize πs ≤ 384 * (W + 1) ^ 3 := by
        have hcub : ((u :: K).length + K.length + 1) ^ 3 ≤ (2 * (W + 1)) ^ 3 := by
          simp only [List.length_cons]; exact Nat.pow_le_pow_left (by omega) 3
        have : 48 * (2 * (W + 1)) ^ 3 = 384 * (W + 1) ^ 3 := by ring
        omega
      simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    · have hKφ' : K ∈ φ' := (List.mem_erase_of_ne hKC).2 hKφ
      by_cases hunK : u.negate ∈ K
      · have hKDs : K ∈ Ds := List.mem_filter.2 ⟨hKφ', decide_eq_true hunK⟩
        obtain ⟨π₁, hp₁, hm₁, hsz₁⟩ := g_proj_and_list OFs (List.mem_map.2 ⟨K, hKDs, rfl⟩)
        obtain ⟨π₂, hp₂, hm₂, hsz₂⟩ := g_clause_weaken
          (outerClauseDQBFUniv_subset P.toDQBFPrefix u K)
        have happ := hp₂.append hp₁
        have h1 : GProof (([Bf], [clauseToQBF K]) :: (π₁ ++ π₂)) := by
          have hc := happ.cut (Γ := [Bf]) (Λ := []) (Ψ := []) (Δ := [clauseToQBF K])
            (A := clauseToQBF (O K)) (List.mem_append_left _ hm₁) (List.mem_append_right _ hm₂)
          simpa only [List.append_nil, List.nil_append] using hc
        have h2 : GProof (([qbfSubst v Bc (cnfToQBF ψ), Bf], [clauseToQBF K]) ::
            ([Bf], [clauseToQBF K]) :: (π₁ ++ π₂)) :=
          h1.subL List.mem_cons_self (fun A hA => by
            rw [List.mem_singleton.1 hA]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        refine ⟨_, h2, List.mem_cons_self, ?_⟩
        have hApp : gProofSize (π₁ ++ π₂) ≤ gProofSize π₁ + gProofSize π₂ := by
          have := gProofSize_append_qt π₂ π₁; omega
        rw [gProofSize_cons_qt, gProofSize_cons_qt]
        have hlenO : (O K).length ≤ K.length := List.length_filter_le _ _
        have hsz₂' : gProofSize π₂ ≤ 128 * (W + 1) ^ 3 := by
          change gProofSize π₂ ≤ 16 * ((O K).length + K.length + 1) ^ 3 at hsz₂
          have hcub : ((O K).length + K.length + 1) ^ 3 ≤ (2 * (W + 1)) ^ 3 :=
            Nat.pow_le_pow_left (by omega) 3
          have : 16 * (2 * (W + 1)) ^ 3 = 128 * (W + 1) ^ 3 := by ring
          omega
        have hsz₁' : gProofSize π₁ ≤ 16 * (W + 1) ^ 2 := by
          rw [List.length_map] at hsz₁
          have hmul := Nat.mul_le_mul (by omega : 4 * (Ds.length + 1) ≤ 4 * (W + 1))
            (by omega : (OFs.map QBF.size).sum + 2 ≤ 4 * (W + 1))
          have : 4 * (W + 1) * (4 * (W + 1)) = 16 * (W + 1) ^ 2 := by ring
          omega
        simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      · obtain ⟨π₁, hp₁, hm₁, hsz₁⟩ := g_proj_and_list
          (ψ.map (fun D => qbfSubst v Bc (clauseToQBF D)))
          (List.mem_map.2 ⟨K, List.mem_cons_of_mem _ hKφ', rfl⟩)
        rw [← qbfSubst_cnfToQBF] at hm₁
        obtain ⟨π₂, hp₂, hm₂, hsz₂⟩ :=
          g_subst_const_clause u (K := K) (K' := K) hunK (fun k hk => Or.inr hk)
        have happ := hp₂.append hp₁
        have h1 : GProof (([qbfSubst v Bc (cnfToQBF ψ)], [clauseToQBF K]) :: (π₁ ++ π₂)) := by
          have hc := happ.cut (Γ := [qbfSubst v Bc (cnfToQBF ψ)]) (Λ := []) (Ψ := [])
            (Δ := [clauseToQBF K]) (A := qbfSubst v Bc (clauseToQBF K))
            (List.mem_append_left _ hm₁) (List.mem_append_right _ hm₂)
          simpa only [List.append_nil, List.nil_append] using hc
        have h2 : GProof (([qbfSubst v Bc (cnfToQBF ψ), Bf], [clauseToQBF K]) ::
            ([qbfSubst v Bc (cnfToQBF ψ)], [clauseToQBF K]) :: (π₁ ++ π₂)) :=
          h1.subL List.mem_cons_self (fun A hA => by
            rw [List.mem_singleton.1 hA]; exact List.mem_cons_self)
        refine ⟨_, h2, List.mem_cons_self, ?_⟩
        have hApp : gProofSize (π₁ ++ π₂) ≤ gProofSize π₁ + gProofSize π₂ := by
          have := gProofSize_append_qt π₂ π₁; omega
        rw [gProofSize_cons_qt, gProofSize_cons_qt]
        have hψlen : ψ.length ≤ W := (cnfLength_le_cnfSize_qt ψ).trans (by omega)
        have hsz₂' : gProofSize π₂ ≤ 384 * (W + 1) ^ 3 := by
          have hcub : (K.length + K.length + 1) ^ 3 ≤ (2 * (W + 1)) ^ 3 :=
            Nat.pow_le_pow_left (by omega) 3
          have : 48 * (2 * (W + 1)) ^ 3 = 384 * (W + 1) ^ 3 := by ring
          omega
        have hsz₁' : gProofSize π₁ ≤ 16 * (W + 1) ^ 2 := by
          rw [List.length_map] at hsz₁
          have hmul := Nat.mul_le_mul (by omega : 4 * (ψ.length + 1) ≤ 4 * (W + 1))
            (by omega :
              ((ψ.map (fun D => qbfSubst v Bc (clauseToQBF D))).map QBF.size).sum + 2 ≤
                4 * (W + 1))
          have : 4 * (W + 1) * (4 * (W + 1)) = 16 * (W + 1) ^ 2 := by ring
          omega
        simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
  obtain ⟨πb1_qf, hpb1_qf, hmb1_qf, hszb1_qf⟩ :=
    g_andR_list (Γ := [qbfSubst v Bc (cnfToQBF ψ), Bf]) (Ψ := []) (φ.map clauseToQBF)
      (1024 * (W + 1) ^ 3) (Nat.mul_pos (by omega) (Nat.pow_pos hW1)) hb1_each
  rw [cnfToQBF_eq_foldr] at hmb1_qf
  -- Lift Branch 1 through `bs₂` (keeping `Bf` on LHS) and apply `allL` with `Bc`.
  have hdisj_b₂_1 : Disjoint (bs₂.map Prod.snd).toFinset
      (qbfBoundVars (qbfSubst v Bc (cnfToQBF ψ)) ∪ qbfBoundVars (cnfToQBF φ)) := by
    rw [qbfBoundVars_subst_qf v Bc (cnfToQBF ψ) hBc_qf (qbfBoundVars_cnfToQBF ψ),
      qbfBoundVars_cnfToQBF]
    simp
  obtain ⟨πb1_l, hpb1_l, hmb1_l, hszb1_l⟩ :=
    g_lift_prefix_ctx bs₂ hpb1_qf hmb1_qf hnd_b₂ hdisj_b₂_1
      (fun F hF => by rw [List.mem_singleton.1 hF]; exact hBf_disj_b₂) (by simp)
  rw [← qbfSubst_prenexToQBF_of_notMem bs₂ v Bc (cnfToQBF ψ) hv_not_b₂] at hmb1_l
  have hv_not_bψ : v ∉ qbfBoundVars (prenexToQBF bs₂ (cnfToQBF ψ)) := by
    simp [qbfBoundVars_prenexToQBF, qbfBoundVars_cnfToQBF, hv_not_b₂]
  have hBc_free : Bc.freeVars = ∅ := by dsimp only [Bc]; cases u.2 <;> rfl
  let πb1_all : List (GSequent ℕ) :=
    ([.all v (prenexToQBF bs₂ (cnfToQBF ψ)), Bf], [prenexToQBF bs₂ (cnfToQBF φ)]) :: πb1_l
  have hb1_all : GProof πb1_all := hpb1_l.allL hmb1_l (by simp [hBc_free]) hv_not_bψ
  let πb1_sw : List (GSequent ℕ) :=
    ([Bf, .all v (prenexToQBF bs₂ (cnfToQBF ψ))], [prenexToQBF bs₂ (cnfToQBF φ)]) :: πb1_all
  have hb1_sw : GProof πb1_sw :=
    hb1_all.subL List.mem_cons_self (fun A hA => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.symm)
  -- Branch 2 (QF): `([cnfToQBF ψ], [cnfToQBF φ, Bf])`.
  obtain ⟨πC, hpC, hmC, hszC⟩ := g_qrat_up_bf (φ' := φ') (Ds := Ds) (C := C) (O := O) (W := W)
    hφ'sz hClen hDs_len fun D hDDs => by
      obtain ⟨hDφ', hunD⟩ := List.mem_filter.1 hDDs
      simp only [decide_eq_true_eq] at hunD
      have hDφ : D ∈ φ := List.mem_of_mem_erase hDφ'
      refine ⟨(clause_length_le_cnfSize hDφ).trans (by omega), List.length_filter_le _ _,
        (hUP D hDφ' hunD).mono fun E hE => ?_⟩
      simp only [List.mem_append, List.mem_map] at hE ⊢
      rcases hE with (h1 | ⟨k, hk, rfl⟩) | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr ⟨k, outerClauseQBF_subset_dqbfUniv P u D (hφV D hDφ) hk, rfl⟩)
      · exact Or.inr h3
  have hb2_each : ∀ F ∈ φ.map clauseToQBF,
      ∃ π : List (GSequent ℕ), GProof π ∧ ([cnfToQBF ψ], [F, Bf]) ∈ π ∧
        gProofSize π ≤ 220000 * (W + 1) ^ 5 := by
    intro F hF
    obtain ⟨K, hKφ, rfl⟩ := List.mem_map.1 hF
    have hKlen : K.length ≤ W := (clause_length_le_cnfSize hKφ).trans (by omega)
    have hszK := qbfSize_clauseToQBF_le K
    by_cases hKC : K = C
    · subst hKC
      have h1 : GProof (([cnfToQBF ψ], [clauseToQBF K, Bf]) :: πC) := hpC.andL1 hmC
      refine ⟨_, h1, List.mem_cons_self, ?_⟩
      rw [gProofSize_cons_qt]
      have hlin5 : (W + 1) ≤ (W + 1) ^ 5 := by
        have h1' : W + 1 ≤ (W + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hW1
        have h2' : (W + 1) ^ 2 ≤ (W + 1) ^ 3 := by
          rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
        have h3' : (W + 1) ^ 3 ≤ (W + 1) ^ 4 := by
          rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
        have h4' : (W + 1) ^ 4 ≤ (W + 1) ^ 5 := by
          rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
        exact h1'.trans (h2'.trans (h3'.trans h4'))
      simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    · have hKφ' : K ∈ φ' := (List.mem_erase_of_ne hKC).2 hKφ
      obtain ⟨πp, hpp, hmp, hszp⟩ := g_proj_cnf φ' hKφ'
      have h1 : GProof (([cnfToQBF ψ], [clauseToQBF K]) :: πp) := hpp.andL1 hmp
      have h2 : GProof (([cnfToQBF ψ], [clauseToQBF K, Bf]) ::
          ([cnfToQBF ψ], [clauseToQBF K]) :: πp) :=
        h1.subR List.mem_cons_self (fun A hA => by
          rw [List.mem_singleton.1 hA]; exact List.mem_cons_self)
      refine ⟨_, h2, List.mem_cons_self, ?_⟩
      rw [gProofSize_cons_qt, gProofSize_cons_qt]
      have hsq5 : (W + 1) ^ 2 ≤ (W + 1) ^ 5 := by
        have h2' : (W + 1) ^ 2 ≤ (W + 1) ^ 3 := by
          rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
        have h3' : (W + 1) ^ 3 ≤ (W + 1) ^ 4 := by
          rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
        exact h2'.trans (h3'.trans (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1))
      have hlin5 : W + 1 ≤ (W + 1) ^ 5 :=
        (by rw [sq]; exact Nat.le_mul_of_pos_right _ hW1 : W + 1 ≤ (W + 1) ^ 2).trans hsq5
      have hszp' : gProofSize πp ≤ 32 * (W + 1) ^ 2 :=
        hszp.trans (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (by omega) 2))
      simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
  obtain ⟨πb2_qf, hpb2_qf, hmb2_qf, hszb2_qf⟩ :=
    g_andR_list (Γ := [cnfToQBF ψ]) (Ψ := [Bf]) (φ.map clauseToQBF) (220000 * (W + 1) ^ 5)
      (Nat.mul_pos (by omega) (Nat.pow_pos hW1)) hb2_each
  rw [cnfToQBF_eq_foldr] at hmb2_qf
  -- Lift Branch 2 through `bs₂` (keeping `Bf` on RHS) and apply `allL` with `.var v`.
  have hdisj_b₂_2 : Disjoint (bs₂.map Prod.snd).toFinset
      (qbfBoundVars (cnfToQBF ψ) ∪ qbfBoundVars (cnfToQBF φ)) := by
    rw [qbfBoundVars_cnfToQBF, qbfBoundVars_cnfToQBF]; simp
  obtain ⟨πb2_l, hpb2_l, hmb2_l, hszb2_l⟩ :=
    g_lift_prefix_ctx bs₂ hpb2_qf hmb2_qf hnd_b₂ hdisj_b₂_2 (by simp)
      (fun F hF => by rw [List.mem_singleton.1 hF]; exact hBf_disj_b₂)
  let πb2_all : List (GSequent ℕ) :=
    ([.all v (prenexToQBF bs₂ (cnfToQBF ψ))], [prenexToQBF bs₂ (cnfToQBF φ), Bf]) :: πb2_l
  have hb2_all : GProof πb2_all :=
    hpb2_l.allL (by rwa [qbfSubst_var_self]) (by simpa [QBF.freeVars_var] using hv_not_bψ) hv_not_bψ
  let πb2_sw : List (GSequent ℕ) :=
    ([.all v (prenexToQBF bs₂ (cnfToQBF ψ))], [Bf, prenexToQBF bs₂ (cnfToQBF φ)]) :: πb2_all
  have hb2_sw : GProof πb2_sw :=
    hb2_all.subR List.mem_cons_self (fun A hA => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.symm)
  -- Cut Branch 2 and Branch 1 on `Bf`, contract, and apply `allR` on `v`.
  have happ_mid : GProof (πb2_sw ++ πb1_sw) := hb1_sw.append hb2_sw
  have hcut_mid : GProof (([.all v (prenexToQBF bs₂ (cnfToQBF ψ)),
      .all v (prenexToQBF bs₂ (cnfToQBF ψ))],
      [prenexToQBF bs₂ (cnfToQBF φ), prenexToQBF bs₂ (cnfToQBF φ)]) :: (πb2_sw ++ πb1_sw)) :=
    happ_mid.cut (List.mem_append_left _ List.mem_cons_self)
      (List.mem_append_right _ List.mem_cons_self)
  have hmid1 : GProof (([.all v (prenexToQBF bs₂ (cnfToQBF ψ))],
      [prenexToQBF bs₂ (cnfToQBF φ), prenexToQBF bs₂ (cnfToQBF φ)]) ::
      ([.all v (prenexToQBF bs₂ (cnfToQBF ψ)), .all v (prenexToQBF bs₂ (cnfToQBF ψ))],
        [prenexToQBF bs₂ (cnfToQBF φ), prenexToQBF bs₂ (cnfToQBF φ)]) :: (πb2_sw ++ πb1_sw)) :=
    hcut_mid.subL List.mem_cons_self (fun A hA => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.elim id id)
  have hmid2 : GProof (([.all v (prenexToQBF bs₂ (cnfToQBF ψ))],
      [prenexToQBF bs₂ (cnfToQBF φ)]) ::
      ([.all v (prenexToQBF bs₂ (cnfToQBF ψ))],
        [prenexToQBF bs₂ (cnfToQBF φ), prenexToQBF bs₂ (cnfToQBF φ)]) ::
      ([.all v (prenexToQBF bs₂ (cnfToQBF ψ)), .all v (prenexToQBF bs₂ (cnfToQBF ψ))],
        [prenexToQBF bs₂ (cnfToQBF φ), prenexToQBF bs₂ (cnfToQBF φ)]) :: (πb2_sw ++ πb1_sw)) :=
    hmid1.subR List.mem_cons_self (fun A hA => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.elim id id)
  have hv_not_bφ : v ∉ qbfBoundVars (prenexToQBF bs₂ (cnfToQBF φ)) := by
    simp [qbfBoundVars_prenexToQBF, qbfBoundVars_cnfToQBF, hv_not_b₂]
  have hallR : GProof (([.all v (prenexToQBF bs₂ (cnfToQBF ψ))],
      [.all v (prenexToQBF bs₂ (cnfToQBF φ))]) :: _) :=
    hmid2.allR (by rw [qbfSubst_var_self]; exact List.mem_cons_self) hv_not_bφ hv_not_bφ
      (fun F hF => by rw [List.mem_singleton.1 hF]; simp [QBF.freeVars_all]) (by simp)
      (by simp [QBF.freeVars_all])
  -- Wrap across `bs₁ ++ (false, v) :: bs_u`.
  have hdisj_topA : Disjoint ((bs₁ ++ (false, v) :: bs_u).map Prod.snd).toFinset
      (qbfBoundVars (prenexToQBF bs₂ (cnfToQBF ψ))) := by
    rw [qbfBoundVars_prenexToQBF, qbfBoundVars_cnfToQBF, Finset.union_empty]
    refine Finset.disjoint_left.2 fun w hw1 hw2 =>
      hnd_top.2.2 w (List.mem_toFinset.1 hw1) w (List.mem_toFinset.1 hw2) rfl
  have hdisj_topB : Disjoint ((bs₁ ++ (false, v) :: bs_u).map Prod.snd).toFinset
      (qbfBoundVars (prenexToQBF bs₂ (cnfToQBF φ))) := by
    rw [qbfBoundVars_prenexToQBF, qbfBoundVars_cnfToQBF, Finset.union_empty]
    refine Finset.disjoint_left.2 fun w hw1 hw2 =>
      hnd_top.2.2 w (List.mem_toFinset.1 hw1) w (List.mem_toFinset.1 hw2) rfl
  obtain ⟨πout, hpout, hmout, hszout⟩ :=
    g_wrap_block_prefix hallR List.mem_cons_self hpol_u hnd_top.1 hdisj_topA hdisj_topB
  rw [← prenexToQBF_append, ← prenexToQBF_append, ← hsplit_assoc] at hmout
  refine ⟨πout, hpout, hmout, ?_⟩
  have hφlen : φ.length ≤ W := (cnfLength_le_cnfSize_qt φ).trans (by omega)
  have hlen_sum : bs₁.length + bs_u.length + bs₂.length + 1 = P.binders.length := by
    have := congrArg List.length hsplit_assoc
    simp only [List.length_append, List.length_cons] at this; omega
  have hφ_sum := qbfSize_map_clause_sum_le φ
  have hpow4 : (W + 1) ^ 4 ≤ (W + 1) ^ 6 := by
    have h1 : (W + 1) ^ 4 ≤ (W + 1) ^ 5 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
    exact h1.trans (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1)
  have hpow3 : (W + 1) ^ 3 ≤ (W + 1) ^ 6 :=
    (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1 : (W + 1) ^ 3 ≤ (W + 1) ^ 4).trans hpow4
  have hpow2 : (W + 1) ^ 2 ≤ (W + 1) ^ 6 :=
    (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1 : (W + 1) ^ 2 ≤ (W + 1) ^ 3).trans hpow3
  have hlin3 : W + 1 ≤ (W + 1) ^ 3 := by
    have h1 : W + 1 ≤ (W + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hW1
    exact h1.trans (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1)
  have hlin5 : W + 1 ≤ (W + 1) ^ 5 := by
    have h1 : (W + 1) ^ 3 ≤ (W + 1) ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
    exact hlin3.trans (h1.trans (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1))
  have hlin6 : W + 1 ≤ (W + 1) ^ 6 :=
    (by rw [sq]; exact Nat.le_mul_of_pos_right _ hW1 : W + 1 ≤ (W + 1) ^ 2).trans hpow2
  have hszb1' : gProofSize πb1_qf ≤ 2048 * (W + 1) ^ 4 := by
    refine hszb1_qf.trans ?_
    have h1 : (φ.map clauseToQBF).length + 1 ≤ W + 1 := by rw [List.length_map]; omega
    have h2 : 1024 * (W + 1) ^ 3 + 8 * (([qbfSubst v Bc (cnfToQBF ψ), Bf].map QBF.size).sum +
        (([] : List (QBF ℕ)).map QBF.size).sum + ((φ.map clauseToQBF).map QBF.size).sum + 4) ≤
        2048 * (W + 1) ^ 3 := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    have h3 := Nat.mul_le_mul h1 h2
    have : (W + 1) * (2048 * (W + 1) ^ 3) = 2048 * (W + 1) ^ 4 := by ring
    omega
  have hszb2' : gProofSize πb2_qf ≤ 250000 * (W + 1) ^ 6 := by
    refine hszb2_qf.trans ?_
    have h1 : (φ.map clauseToQBF).length + 1 ≤ W + 1 := by rw [List.length_map]; omega
    have h2 : 220000 * (W + 1) ^ 5 + 8 * (([cnfToQBF ψ].map QBF.size).sum +
        ([Bf].map QBF.size).sum + ((φ.map clauseToQBF).map QBF.size).sum + 4) ≤
        250000 * (W + 1) ^ 5 := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    have h3 := Nat.mul_le_mul h1 h2
    have : (W + 1) * (250000 * (W + 1) ^ 5) = 250000 * (W + 1) ^ 6 := by ring
    omega
  have hszb2_sw : gProofSize πb2_sw ≤ gProofSize πb2_l + 2 * (bs₂.length + (cnfToQBF ψ).size +
      bs₂.length + (cnfToQBF φ).size + Bf.size + 3) := by
    dsimp only [πb2_sw, πb2_all]
    simp only [gProofSize_cons_qt, gSequentSize_eq_sum, qbfSize_prenexToQBF, List.map_cons,
      List.map_nil,
      List.sum_cons, List.sum_nil, QBF.size]
    omega
  have hszb1_sw : gProofSize πb1_sw ≤ gProofSize πb1_l + 2 * (bs₂.length + (cnfToQBF ψ).size +
      bs₂.length + (cnfToQBF φ).size + Bf.size + 3) := by
    dsimp only [πb1_sw, πb1_all]
    simp only [gProofSize_cons_qt, gSequentSize_eq_sum, qbfSize_prenexToQBF, List.map_cons,
      List.map_nil,
      List.sum_cons, List.sum_nil, QBF.size]
    omega
  have hApp_mid : gProofSize (πb2_sw ++ πb1_sw) ≤ gProofSize πb2_sw + gProofSize πb1_sw := by
    have := gProofSize_append_qt πb1_sw πb2_sw; omega
  rw [gProofSize_cons_qt, gProofSize_cons_qt, gProofSize_cons_qt, gProofSize_cons_qt] at hszout
  have hcub : (bs₁.length + bs_u.length + 2) ^ 2 *
      (bs₁.length + bs_u.length + (bs₂.length + (cnfToQBF ψ).size) +
        (bs₂.length + (cnfToQBF φ).size) + 8) ≤ 64 * (W + 1) ^ 3 := by
    have h1 : (bs₁.length + bs_u.length + 2) ^ 2 ≤ (2 * (W + 1)) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h2 : bs₁.length + bs_u.length + (bs₂.length + (cnfToQBF ψ).size) +
        (bs₂.length + (cnfToQBF φ).size) + 8 ≤ 16 * (W + 1) := by omega
    have h3 := Nat.mul_le_mul h1 h2
    have : (2 * (W + 1)) ^ 2 * (16 * (W + 1)) = 64 * (W + 1) ^ 3 := by ring
    omega
  have hcub96 : 96 * (bs₁.length + bs_u.length + 2) ^ 2 *
      (bs₁.length + bs_u.length + (bs₂.length + (cnfToQBF ψ).size) +
        (bs₂.length + (cnfToQBF φ).size) + 8) ≤ 96 * (64 * (W + 1) ^ 3) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 96 hcub
  simp only [gSequentSize_eq_sum, qbfSize_prenexToQBF, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, QBF.size, Nat.add_zero] at hszout hszb1_l hszb2_l
  have hb1_l' : gProofSize πb1_l ≤ gProofSize πb1_qf + 64 * (W + 1) ^ 2 := by
    have hmul := Nat.mul_le_mul (by omega : 4 * bs₂.length ≤ 4 * (W + 1))
      (by omega : bs₂.length + (qbfSubst v Bc (cnfToQBF ψ)).size + (cnfToQBF φ).size +
        Bf.size + 4 ≤ 16 * (W + 1))
    have : 4 * (W + 1) * (16 * (W + 1)) = 64 * (W + 1) ^ 2 := by ring
    omega
  have hb2_l' : gProofSize πb2_l ≤ gProofSize πb2_qf + 64 * (W + 1) ^ 2 := by
    have hmul := Nat.mul_le_mul (by omega : 4 * bs₂.length ≤ 4 * (W + 1))
      (by omega : bs₂.length + (cnfToQBF ψ).size + (cnfToQBF φ).size +
        Bf.size + 4 ≤ 16 * (W + 1))
    have : 4 * (W + 1) * (16 * (W + 1)) = 64 * (W + 1) ^ 2 := by ring
    omega
  omega

/-! ### 2. Full **G** P-Simulation, Soundness, and True-QBF Half of Corollary 7 -/

/-- **G** p-simulates satisfaction (true-QBF) QRAT: any bounded derivation
`QRATTrueProofBounded P₀ φ₀ W P [] s` yields a **G** derivation of
`([], [prenexToQBF P₀.binders (cnfToQBF φ₀)])` of size `O((s + 1) * (W + 1)^6)`. -/
theorem G_psim_qrat_true :
    ∃ k : ℕ, ∀ {P₀ P : PrenexPrefix ℕ} {φ₀ φ : CNF ℕ} {s W : ℕ},
      (∀ C ∈ φ₀, ∀ l ∈ C, l.1 ∈ P₀.toDQBFPrefix.allVars) →
      QRATTrueProofBounded P₀ φ₀ W P φ s →
      φ = [] →
      ∃ π : List (GSequent ℕ), GProof π ∧
        ([], [prenexToQBF P₀.binders (cnfToQBF φ₀)]) ∈ π ∧
        gProofSize π ≤ k * (s + 1) * (W + 1) ^ 6 := by
  refine ⟨500000, fun {P₀ P φ₀ φ s W} hφ₀V hproof hnil => ?_⟩
  have hsim : ∀ {P' : PrenexPrefix ℕ} {φ' : CNF ℕ} {t : ℕ},
      QRATTrueProofBounded P₀ φ₀ W P' φ' t →
      (∀ C ∈ φ', ∀ l ∈ C, l.1 ∈ P'.toDQBFPrefix.allVars) ∧
      cnfSize φ' + P'.binders.length ≤ W ∧
      ∃ π : List (GSequent ℕ), GProof π ∧
        ([prenexToQBF P'.binders (cnfToQBF φ')], [prenexToQBF P₀.binders (cnfToQBF φ₀)]) ∈ π ∧
        gProofSize π ≤ (t + 1) * (450000 * (W + 1) ^ 6) := by
    intro P' φ' t hpr
    have hW1 : 1 ≤ W + 1 := Nat.succ_pos W
    have hlin6 : W + 1 ≤ (W + 1) ^ 6 := by
      have h1 : W + 1 ≤ (W + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hW1
      have h2 : (W + 1) ^ 2 ≤ (W + 1) ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
      have h3 : (W + 1) ^ 3 ≤ (W + 1) ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
      have h4 : (W + 1) ^ 4 ≤ (W + 1) ^ 5 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
      exact h1.trans (h2.trans (h3.trans (h4.trans
        (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1))))
    have hsq6 : (W + 1) ^ 2 ≤ (W + 1) ^ 6 := by
      have h2 : (W + 1) ^ 2 ≤ (W + 1) ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
      have h3 : (W + 1) ^ 3 ≤ (W + 1) ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
      have h4 : (W + 1) ^ 4 ≤ (W + 1) ^ 5 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
      exact h2.trans (h3.trans (h4.trans (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1)))
    have hpow56 : (W + 1) ^ 5 ≤ (W + 1) ^ 6 := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
    -- Helper to compose step `([Q'], [Q])` with IH `([Q], [Q₀])`.
    have hcomp : ∀ {Q' Q Q₀ : QBF ℕ} {π₁ π₂ : List (GSequent ℕ)} {t' : ℕ},
        GProof π₁ → ([Q'], [Q]) ∈ π₁ → gProofSize π₁ ≤ 420000 * (W + 1) ^ 6 →
        GProof π₂ → ([Q], [Q₀]) ∈ π₂ → gProofSize π₂ ≤ (t' + 1) * (450000 * (W + 1) ^ 6) →
        Q'.size + Q₀.size ≤ 16 * (W + 1) →
        ∃ π : List (GSequent ℕ), GProof π ∧ ([Q'], [Q₀]) ∈ π ∧
          gProofSize π ≤ (t' + 1 + 1) * (450000 * (W + 1) ^ 6) := by
      intro Q' Q Q₀ π₁ π₂ t' hp₁ hm₁ hsz₁ hp₂ hm₂ hsz₂ hQsz
      have happ := hp₂.append hp₁
      have hcut : GProof (([Q'], [Q₀]) :: (π₁ ++ π₂)) := by
        have hc := happ.cut (Γ := [Q']) (Λ := []) (Ψ := []) (Δ := [Q₀]) (A := Q)
          (List.mem_append_left _ hm₁) (List.mem_append_right _ hm₂)
        simpa only [List.append_nil, List.nil_append] using hc
      refine ⟨_, hcut, List.mem_cons_self, ?_⟩
      rw [gProofSize_cons_qt]
      have hApp : gProofSize (π₁ ++ π₂) ≤ gProofSize π₁ + gProofSize π₂ := by
        have := gProofSize_append_qt π₂ π₁; omega
      simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have hmul : (t' + 1 + 1) * (450000 * (W + 1) ^ 6) =
          (t' + 1) * (450000 * (W + 1) ^ 6) + 450000 * (W + 1) ^ 6 := by ring
      omega
    have hW0 : cnfSize φ₀ + P₀.binders.length ≤ W := qratTrueProofBounded_init_bound hproof
    have hQ0sz : (prenexToQBF P₀.binders (cnfToQBF φ₀)).size ≤ 5 * W + 1 := by
      rw [qbfSize_prenexToQBF]; have := qbfSize_cnfToQBF_le φ₀; omega
    induction hpr with
    | init hW =>
      refine ⟨hφ₀V, hW, [([prenexToQBF P₀.binders (cnfToQBF φ₀)],
          [prenexToQBF P₀.binders (cnfToQBF φ₀)])],
        GProof.nil.id _, List.mem_cons_self, ?_⟩
      simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      omega
    | @add P φ t C _ hCV hW ih =>
      obtain ⟨hφV, hWprev, π₀, hp₀, hm₀, hsz₀⟩ := ih
      have hV' : ∀ D ∈ C :: φ, ∀ l ∈ D, l.1 ∈ P.toDQBFPrefix.allVars := fun D hD => by
        rcases List.mem_cons.1 hD with rfl | hD'
        · exact hCV
        · exact hφV D hD'
      have hmat : GProof [([cnfToQBF (C :: φ)], [cnfToQBF φ]), ([cnfToQBF φ], [cnfToQBF φ])] :=
        (GProof.nil.id (cnfToQBF φ)).andL1 List.mem_cons_self
      obtain ⟨πs, hps, hms, hszs⟩ := g_lift_prefix_ctx P.binders hmat List.mem_cons_self P.nodup
        (by rw [qbfBoundVars_cnfToQBF, qbfBoundVars_cnfToQBF]; simp) (by simp) (by simp)
      refine ⟨hV', hW, hcomp hps hms ?_ hp₀ hm₀ hsz₀ ?_⟩
      · have h1 := qbfSize_cnfToQBF_le φ
        have h2 := qbfSize_cnfToQBF_le (C :: φ)
        simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil,
          List.sum_cons,
          List.sum_nil] at hszs ⊢
        have hmul := Nat.mul_le_mul (by omega : 4 * P.binders.length ≤ 4 * (W + 1))
          (by omega : P.binders.length + (cnfToQBF (C :: φ)).size + (cnfToQBF φ).size + 0 + 0 + 4 ≤
            12 * (W + 1))
        have : 4 * (W + 1) * (12 * (W + 1)) = 48 * (W + 1) ^ 2 := by ring
        omega
      · rw [qbfSize_prenexToQBF]; have := qbfSize_cnfToQBF_le (C :: φ); omega
    | @ate P φ t C _ hC hup ih =>
      obtain ⟨hφV, hWprev, π₀, hp₀, hm₀, hsz₀⟩ := ih
      set φ' := φ.erase C
      have hφ'sz : cnfSize φ' ≤ cnfSize φ := cnfSize_erase_le_qt φ C
      have hClen : C.length ≤ W := (clause_length_le_cnfSize hC).trans (by omega)
      obtain ⟨πC, hpC, hmC, hszC⟩ := g_upRefutes_to_clause C φ' hup
      have hEach : ∀ F ∈ φ.map clauseToQBF,
          ∃ π : List (GSequent ℕ), GProof π ∧ ([cnfToQBF φ'], [F]) ∈ π ∧
            gProofSize π ≤ 40000 * (W + 1) ^ 4 := by
        intro F hF
        obtain ⟨D, hDφ, rfl⟩ := List.mem_map.1 hF
        by_cases hDC : D = C
        · subst hDC
          refine ⟨πC, hpC, hmC, ?_⟩
          have hpow : (2 * D.length + cnfSize φ' + 1) ^ 4 ≤ (3 * (W + 1)) ^ 4 :=
            Nat.pow_le_pow_left (by omega) 4
          have h3 : (3 * (W + 1)) ^ 4 = 81 * (W + 1) ^ 4 := by ring
          omega
        · obtain ⟨πp, hpp, hmp, hszp⟩ := g_proj_cnf φ' ((List.mem_erase_of_ne hDC).2 hDφ)
          refine ⟨πp, hpp, hmp, ?_⟩
          have hsq4 : (cnfSize φ' + 1) ^ 2 ≤ (W + 1) ^ 4 := by
            have h1 : (cnfSize φ' + 1) ^ 2 ≤ (W + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            have h2 : (W + 1) ^ 2 ≤ (W + 1) ^ 3 := by
              rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
            exact h1.trans (h2.trans (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1))
          omega
      obtain ⟨πm, hpm, hmm, hszm⟩ :=
        g_andR_list (Γ := [cnfToQBF φ']) (Ψ := []) (φ.map clauseToQBF) (40000 * (W + 1) ^ 4)
          (Nat.mul_pos (by omega) (Nat.pow_pos hW1)) hEach
      rw [cnfToQBF_eq_foldr] at hmm
      obtain ⟨πs, hps, hms, hszs⟩ := g_lift_prefix_ctx P.binders hpm hmm P.nodup
        (by rw [qbfBoundVars_cnfToQBF, qbfBoundVars_cnfToQBF]; simp) (by simp) (by simp)
      refine ⟨fun D hD => hφV D (List.mem_of_mem_erase hD), by omega,
        hcomp hps hms ?_ hp₀ hm₀ hsz₀ ?_⟩
      · have hφlen : (φ.map clauseToQBF).length + 1 ≤ W + 1 := by
          rw [List.length_map]; have := cnfLength_le_cnfSize_qt φ; omega
        have h1 := qbfSize_cnfToQBF_le φ
        have h2 := qbfSize_cnfToQBF_le φ'
        have h3 := qbfSize_map_clause_sum_le φ
        have hszm' : gProofSize πm ≤ (W + 1) * (40000 * (W + 1) ^ 4 + 8 * (8 * W + 10)) := by
          refine hszm.trans (Nat.mul_le_mul hφlen ?_)
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
        have hmul : (W + 1) * (40000 * (W + 1) ^ 4) = 40000 * (W + 1) ^ 5 := by ring
        have hlin2 : (W + 1) * (8 * (8 * W + 10)) ≤ 80 * (W + 1) ^ 2 := by
          have := Nat.mul_le_mul_left (W + 1) (by omega : 8 * (8 * W + 10) ≤ 80 * (W + 1))
          have : (W + 1) * (80 * (W + 1)) = 80 * (W + 1) ^ 2 := by ring
          omega
        have hszm'' : gProofSize πm ≤ 40000 * (W + 1) ^ 5 + 80 * (W + 1) ^ 2 := by
          rw [Nat.mul_add] at hszm'; omega
        simp only [List.map_nil, List.sum_nil] at hszs
        have hmul2 := Nat.mul_le_mul (by omega : 4 * P.binders.length ≤ 4 * (W + 1))
          (by omega : P.binders.length + (cnfToQBF φ').size + (cnfToQBF φ).size + 0 + 0 + 4 ≤
            12 * (W + 1))
        have : 4 * (W + 1) * (12 * (W + 1)) = 48 * (W + 1) ^ 2 := by ring
        omega
      · rw [qbfSize_prenexToQBF]; have := qbfSize_cnfToQBF_le φ'; omega
    | @qrate P φ t C l _ hC hlC hlE hUP ih =>
      obtain ⟨hφV, hWprev, π₀, hp₀, hm₀, hsz₀⟩ := ih
      obtain ⟨πs, hps, hms, hszs⟩ := g_step_qrate hWprev hφV hC hlC hlE hUP
      have hφ'sz : cnfSize (φ.erase C) ≤ cnfSize φ := cnfSize_erase_le_qt φ C
      refine ⟨fun D hD => hφV D (List.mem_of_mem_erase hD), by omega,
        hcomp hps hms (hszs.trans (by omega)) hp₀ hm₀ hsz₀ ?_⟩
      rw [qbfSize_prenexToQBF]; have := qbfSize_cnfToQBF_le (φ.erase C); omega
    | @qratuAdd P φ t C u _ hC huU hnoNeg hUP hW ih =>
      obtain ⟨hφV, hWprev, π₀, hp₀, hm₀, hsz₀⟩ := ih
      obtain ⟨πs, hps, hms, hszs⟩ := g_step_qratuAdd hWprev hW hφV hC huU hnoNeg hUP
      have hV' : ∀ D ∈ (u :: C) :: φ.erase C, ∀ l ∈ D, l.1 ∈ P.toDQBFPrefix.allVars :=
        fun D hD l hl => by
          rcases List.mem_cons.1 hD with rfl | hD'
          · rcases List.mem_cons.1 hl with rfl | hl'
            · exact Finset.mem_union_left _ ((P.mem_univVars_iff l.1).2 huU)
            · exact hφV C hC l hl'
          · exact hφV D (List.mem_of_mem_erase hD') l hl
      refine ⟨hV', hW, hcomp hps hms (hszs.trans (by omega)) hp₀ hm₀ hsz₀ ?_⟩
      rw [qbfSize_prenexToQBF]; have := qbfSize_cnfToQBF_le ((u :: C) :: φ.erase C); omega
    | @shrinkPrefix P P' φ t _ hsub hdrop ih =>
      obtain ⟨hφV, hWprev, π₀, hp₀, hm₀, hsz₀⟩ := ih
      have hdrop_fv : ∀ p ∈ P.binders, p ∉ P'.binders → p.2 ∉ (cnfToQBF φ).freeVars := by
        intro p hp hp' hfv
        have hsubV : (cnfToQBF φ).freeVars ⊆ (P'.binders.map Prod.snd).toFinset := by
          refine qbfFreeVars_cnfToQBF_subset φ fun C hC l hl => ?_
          have hP : (false, l.1) ∈ P.binders ∨ (true, l.1) ∈ P.binders := by
            rcases Finset.mem_union.1 (hφV C hC l hl) with hU | hE
            · exact Or.inl ((P.mem_univVars_iff l.1).1 hU)
            · exact Or.inr ((P.mem_existVars_iff l.1).1 hE)
          rcases hP with hU | hE
          · by_cases hm : (false, l.1) ∈ P'.binders
            · exact List.mem_toFinset.2 (List.mem_map.2 ⟨(false, l.1), hm, rfl⟩)
            · exact absurd rfl (hdrop (false, l.1) hU hm C hC l hl)
          · by_cases hm : (true, l.1) ∈ P'.binders
            · exact List.mem_toFinset.2 (List.mem_map.2 ⟨(true, l.1), hm, rfl⟩)
            · exact absurd rfl (hdrop (true, l.1) hE hm C hC l hl)
        have hmem_m : p.2 ∈ P'.binders.map Prod.snd := List.mem_toFinset.1 (hsubV hfv)
        obtain ⟨⟨q', w⟩, hqw, heq⟩ := List.mem_map.1 hmem_m
        simp only at heq; subst heq
        have hqwP : (q', p.2) ∈ P.binders := hsub.subset hqw
        have hqeq : q' = p.1 := by
          rcases p with ⟨qp, v⟩
          by_contra hne
          have hne' : q' = !qp := by cases qp <;> cases q' <;> simp_all
          subst hne'
          cases qp
          · exact Finset.disjoint_left.1 P.toDQBFPrefix.disjoint
              ((P.mem_univVars_iff v).2 hp) ((P.mem_existVars_iff v).2 hqwP)
          · exact Finset.disjoint_left.1 P.toDQBFPrefix.disjoint
              ((P.mem_univVars_iff v).2 hqwP) ((P.mem_existVars_iff v).2 hp)
        rcases p with ⟨qp, vp⟩
        dsimp only at hqeq hqw
        exact hp' (hqeq ▸ hqw)
      obtain ⟨πs, hps, hms, hszs⟩ :=
        g_step_shrink P.binders P'.binders (cnfToQBF φ) hsub P.nodup (qbfBoundVars_cnfToQBF φ)
          hdrop_fv
      have hV' : ∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ P'.toDQBFPrefix.allVars := fun C hC l hl => by
        rcases Finset.mem_union.1 (hφV C hC l hl) with hU | hE
        · have hm : (false, l.1) ∈ P.binders := (P.mem_univVars_iff l.1).1 hU
          by_cases hm' : (false, l.1) ∈ P'.binders
          · exact Finset.mem_union_left _ ((P'.mem_univVars_iff l.1).2 hm')
          · exact absurd rfl (hdrop (false, l.1) hm hm' C hC l hl)
        · have hm : (true, l.1) ∈ P.binders := (P.mem_existVars_iff l.1).1 hE
          by_cases hm' : (true, l.1) ∈ P'.binders
          · exact Finset.mem_union_right _ ((P'.mem_existVars_iff l.1).2 hm')
          · exact absurd rfl (hdrop (true, l.1) hm hm' C hC l hl)
      have hlen' : P'.binders.length ≤ P.binders.length := hsub.length_le
      refine ⟨hV', by omega, hcomp hps hms ?_ hp₀ hm₀ hsz₀ ?_⟩
      · have hszφ := qbfSize_cnfToQBF_le φ
        have hmul := Nat.mul_le_mul (by omega : 16 * (P.binders.length + 1) ≤ 16 * (W + 1))
          (by omega : P.binders.length + (cnfToQBF φ).size + 4 ≤ 8 * (W + 1))
        have : 16 * (W + 1) * (8 * (W + 1)) = 128 * (W + 1) ^ 2 := by ring
        omega
      · rw [qbfSize_prenexToQBF]; have := qbfSize_cnfToQBF_le φ; omega
  obtain ⟨_, hWfin, π₁, hp₁, hm₁, hsz₁⟩ := hsim hproof
  have hW0 : cnfSize φ₀ + P₀.binders.length ≤ W := qratTrueProofBounded_init_bound hproof
  subst hnil
  obtain ⟨πtop, hptop, hmtop, hsztop⟩ := g_prenex_top P.binders P.nodup
  have happ := hp₁.append hptop
  have hcut : GProof (([], [prenexToQBF P₀.binders (cnfToQBF φ₀)]) :: (πtop ++ π₁)) := by
    have hc := happ.cut (Γ := []) (Λ := []) (Ψ := []) (Δ := [prenexToQBF P₀.binders (cnfToQBF φ₀)])
      (A := prenexToQBF P.binders .top) (List.mem_append_left _ hmtop)
      (List.mem_append_right _ hm₁)
    simpa only [List.nil_append] using hc
  refine ⟨_, hcut, List.mem_cons_self, ?_⟩
  rw [gProofSize_cons_qt]
  have hApp : gProofSize (πtop ++ π₁) ≤ gProofSize πtop + gProofSize π₁ := by
    have := gProofSize_append_qt π₁ πtop; omega
  have hQ0sz : (prenexToQBF P₀.binders (cnfToQBF φ₀)).size ≤ 5 * W + 1 := by
    rw [qbfSize_prenexToQBF]; have := qbfSize_cnfToQBF_le φ₀; omega
  have hW1 : 1 ≤ W + 1 := Nat.succ_pos W
  have hsq6 : (W + 1) ^ 2 ≤ (W + 1) ^ 6 := by
    have h2 : (W + 1) ^ 2 ≤ (W + 1) ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
    have h3 : (W + 1) ^ 3 ≤ (W + 1) ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
    have h4 : (W + 1) ^ 4 ≤ (W + 1) ^ 5 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1
    exact h2.trans (h3.trans (h4.trans (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hW1)))
  have hlin6 : W + 1 ≤ (W + 1) ^ 6 :=
    (by rw [sq]; exact Nat.le_mul_of_pos_right _ hW1 : W + 1 ≤ (W + 1) ^ 2).trans hsq6
  have hlenP : P.binders.length ≤ W := by
    simp only [cnfSize_eq_sum, List.map_nil, List.sum_nil] at hWfin; omega
  have hPsq : (P.binders.length + 1) ^ 2 ≤ (W + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hmul : 500000 * (s + 1) * (W + 1) ^ 6 =
      (s + 1) * (450000 * (W + 1) ^ 6) + (s + 1) * (50000 * (W + 1) ^ 6) := by ring
  have hmul2 : 50000 * (W + 1) ^ 6 ≤ (s + 1) * (50000 * (W + 1) ^ 6) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
  simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- Soundness of satisfaction (true-QBF) QRAT: if `QRATTrueProves P₀ φ₀` on a closed prenex CNF
QBF, then `prenexToQBF P₀.binders (cnfToQBF φ₀)` evaluates to `true` under every assignment. -/
theorem qratTrue_sound {P₀ : PrenexPrefix ℕ} {φ₀ : CNF ℕ}
    (hφ₀V : ∀ C ∈ φ₀, ∀ l ∈ C, l.1 ∈ P₀.toDQBFPrefix.allVars)
    (h : QRATTrueProves P₀ φ₀) (σ : ℕ → Bool) :
    (prenexToQBF P₀.binders (cnfToQBF φ₀)).eval σ = true := by
  obtain ⟨P, s, hpr⟩ := h
  obtain ⟨W, hW⟩ := hpr.exists_bound
  obtain ⟨k, hG⟩ := G_psim_qrat_true
  obtain ⟨π, hp, hm, _⟩ := hG hφ₀V hW rfl
  obtain ⟨B, hB, hv⟩ := G_sound hp _ hm σ (by simp)
  rw [List.mem_singleton.1 hB] at hv
  exact hv

/-- **Corollary 7 (true-QBF half, `mainlncs.tex:2107`)**: `IndExtFrege + ∀red` p-simulates
satisfaction QRAT on true QBFs (by refuting the dual QBF `(dualPrenex P₀, ¬φ₀)` in polynomial size
via `G_psim_qrat_true` and Theorem 4 `indExtFrege_psim_G_true`). -/
theorem indExtFrege_psim_qrat_true :
    ∃ k B : ℕ, ∀ {P₀ P : PrenexPrefix ℕ} {φ₀ φ : CNF ℕ} {s W : ℕ},
      (∀ C ∈ φ₀, ∀ l ∈ C, l.1 ∈ P₀.toDQBFPrefix.allVars) →
      QRATTrueProofBounded P₀ φ₀ W P φ s →
      φ = [] →
      ∃ pfx' L' s',
        s' ≤ k * ((s + 1) * (W + 1) ^ 6) ^ 6 ∧
        IndExtFregeProof (dualPrenex P₀).toDQBFPrefix
          [Proposition.neg (propConj (φ₀.map clauseToProp))] pfx' L' s' ∧
        .falsum ∈ L' ∧
        ∀ A ∈ L', propSize A ≤ B * ((s + 1) * (W + 1) ^ 6) ^ 2 := by
  obtain ⟨kG, hG⟩ := G_psim_qrat_true
  obtain ⟨kT, BT, hT⟩ := indExtFrege_psim_G_true
  refine ⟨kT * kG ^ 6, BT * kG ^ 2, fun {P₀ P φ₀ φ s W} hφ₀V hproof hnil => ?_⟩
  obtain ⟨π, hp, hm, hsz⟩ := hG hφ₀V hproof hnil
  obtain ⟨pfx', L', s', hs', hpr, hbot, hB⟩ := hT hφ₀V hp hm
  refine ⟨pfx', L', s', ?_, hpr, hbot, fun A hA => ?_⟩
  · have hpow : (gProofSize π) ^ 6 ≤ (kG * ((s + 1) * (W + 1) ^ 6)) ^ 6 :=
      Nat.pow_le_pow_left (by rw [mul_assoc] at hsz; exact hsz) 6
    calc s' ≤ kT * (gProofSize π) ^ 6 := hs'
      _ ≤ kT * (kG * ((s + 1) * (W + 1) ^ 6)) ^ 6 := Nat.mul_le_mul_left _ hpow
      _ = (kT * kG ^ 6) * ((s + 1) * (W + 1) ^ 6) ^ 6 := by ring
  · have hpow : (gProofSize π) ^ 2 ≤ (kG * ((s + 1) * (W + 1) ^ 6)) ^ 2 :=
      Nat.pow_le_pow_left (by rw [mul_assoc] at hsz; exact hsz) 2
    calc propSize A ≤ BT * (gProofSize π) ^ 2 := hB A hA
      _ ≤ BT * (kG * ((s + 1) * (W + 1) ^ 6)) ^ 2 := Nat.mul_le_mul_left _ hpow
      _ = (BT * kG ^ 2) * ((s + 1) * (W + 1) ^ 6) ^ 2 := by ring

end Papers.arxiv_2505_20069
