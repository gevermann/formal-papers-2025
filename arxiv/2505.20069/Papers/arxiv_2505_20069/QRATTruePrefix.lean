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

public import Papers.arxiv_2505_20069.QRATTrueSetup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prefix Lifting, Block Swapping, and Substitution Helpers in **G** for True-QBF QRAT

This module provides polynomial-size **G** proof combinators for quantifier-prefix lifting
(`g_lift_prefix_ctx`), homogeneous quantifier-block moves (`g_block_move`), witness substitution
inside clauses (`g_lit_in_subst_clause`, `g_clause_weaken_subst`, `g_clause_to_subst_or_flip`,
`g_subst_const_clause`), prefix shrinking (`g_step_shrink`), and top-matrix tautology
(`g_prenex_top`) used by `QRATTrue.lean`.

## Main results

- `Papers.arxiv_2505_20069.g_lift_prefix_ctx`: lifts a **G** derivation under a quantifier prefix.
- `Papers.arxiv_2505_20069.g_block_move`: moves a quantifier inside a homogeneous block.
- `Papers.arxiv_2505_20069.g_clause_to_subst_or_flip`: witness-substitution clause implication.
- `Papers.arxiv_2505_20069.g_subst_const_clause`: constant-substitution clause implication.
- `Papers.arxiv_2505_20069.g_step_shrink`, `Papers.arxiv_2505_20069.g_prenex_top`.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

/-! ### 3. Prefix Lifting, Block Swapping, and Substitution Helpers in **G** -/

/-- Lift a **G** derivation `(A :: Γ, B :: Ψ)` through a prenex binder prefix `bs`, preserving
side contexts `Γ` and `Ψ` whose free variables are disjoint from `bs`. -/
theorem g_lift_prefix_ctx (bs : List (Bool × ℕ)) {Γ Ψ : List (QBF ℕ)} {A B : QBF ℕ}
    {π : List (GSequent ℕ)} (hp : GProof π) (hm : (A :: Γ, B :: Ψ) ∈ π)
    (hnd : (bs.map Prod.snd).Nodup)
    (hdisjB : Disjoint (bs.map Prod.snd).toFinset (qbfBoundVars A ∪ qbfBoundVars B))
    (hΓ : ∀ F ∈ Γ, Disjoint F.freeVars (bs.map Prod.snd).toFinset)
    (hΨ : ∀ F ∈ Ψ, Disjoint F.freeVars (bs.map Prod.snd).toFinset) :
    ∃ π', GProof π' ∧ (prenexToQBF bs A :: Γ, prenexToQBF bs B :: Ψ) ∈ π' ∧
      gProofSize π' ≤ gProofSize π + 4 * bs.length *
        (bs.length + A.size + B.size + (Γ.map QBF.size).sum + (Ψ.map QBF.size).sum + 4) := by
  induction bs with
  | nil => exact ⟨π, hp, hm, by simp⟩
  | cons p rest ih =>
    rcases p with ⟨q, x⟩
    simp only [List.map_cons, List.nodup_cons, List.toFinset_cons, Finset.disjoint_insert_left,
      Finset.mem_union, not_or] at hnd hdisjB
    obtain ⟨π₀, hp₀, hm₀, hsz₀⟩ := ih hnd.2 hdisjB.2
      (fun F hF => Finset.disjoint_of_subset_right (Finset.subset_insert x _)
        (by simpa only [List.map_cons, List.toFinset_cons] using hΓ F hF))
      (fun F hF => Finset.disjoint_of_subset_right (Finset.subset_insert x _)
        (by simpa only [List.map_cons, List.toFinset_cons] using hΨ F hF))
    set PA := prenexToQBF rest A
    set PB := prenexToQBF rest B
    have hx_not_PA : x ∉ qbfBoundVars PA := by
      simp only [PA, qbfBoundVars_prenexToQBF, Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨hnd.1, hdisjB.1.1⟩
    have hx_not_PB : x ∉ qbfBoundVars PB := by
      simp only [PB, qbfBoundVars_prenexToQBF, Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨hnd.1, hdisjB.1.2⟩
    have hdisj_xPA : Disjoint (QBF.var x).freeVars (qbfBoundVars PA) := by
      simpa [QBF.freeVars_var] using hx_not_PA
    have hdisj_xPB : Disjoint (QBF.var x).freeVars (qbfBoundVars PB) := by
      simpa [QBF.freeVars_var] using hx_not_PB
    have hx_not_Γ : ∀ F ∈ Γ, x ∉ F.freeVars := fun F hF =>
      (Finset.disjoint_insert_right.1 (by simpa using hΓ F hF)).1
    have hx_not_Ψ : ∀ F ∈ Ψ, x ∉ F.freeVars := fun F hF =>
      (Finset.disjoint_insert_right.1 (by simpa using hΨ F hF)).1
    have hPA_sz : PA.size = rest.length + A.size := qbfSize_prenexToQBF rest A
    have hPB_sz : PB.size = rest.length + B.size := qbfSize_prenexToQBF rest B
    cases q
    · have h1 : GProof ((.all x PA :: Γ, PB :: Ψ) :: π₀) :=
        hp₀.allL (by rwa [qbfSubst_var_self]) hdisj_xPA hx_not_PA
      have h2 : GProof ((.all x PA :: Γ, .all x PB :: Ψ) :: (.all x PA :: Γ, PB :: Ψ) :: π₀) :=
        h1.allR (by rw [qbfSubst_var_self]; exact List.mem_cons_self) hx_not_PB hx_not_PB
          (fun F hF => by
            rcases List.mem_cons.1 hF with rfl | hF
            · simp [QBF.freeVars_all]
            · exact hx_not_Γ F hF)
          hx_not_Ψ (by simp [QBF.freeVars_all])
      refine ⟨_, h2, List.mem_cons_self, ?_⟩
      rw [gProofSize_cons_qt, gProofSize_cons_qt]
      simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons, QBF.size, List.length_cons,
        hPA_sz, hPB_sz] at hsz₀ ⊢
      nlinarith
    · have h1 : GProof ((PA :: Γ, .ex x PB :: Ψ) :: π₀) :=
        hp₀.exR (by rwa [qbfSubst_var_self]) hdisj_xPB hx_not_PB
      have h2 : GProof ((.ex x PA :: Γ, .ex x PB :: Ψ) :: (PA :: Γ, .ex x PB :: Ψ) :: π₀) :=
        h1.exL (by rw [qbfSubst_var_self]; exact List.mem_cons_self) hx_not_PA hx_not_PA
          hx_not_Γ
          (fun F hF => by
            rcases List.mem_cons.1 hF with rfl | hF
            · simp [QBF.freeVars_ex]
            · exact hx_not_Ψ F hF)
          (by simp [QBF.freeVars_ex])
      refine ⟨_, h2, List.mem_cons_self, ?_⟩
      rw [gProofSize_cons_qt, gProofSize_cons_qt]
      simp only [gSequentSize_eq_sum, List.map_cons, List.sum_cons, QBF.size, List.length_cons,
        hPA_sz, hPB_sz] at hsz₀ ⊢
      nlinarith

/-- Swap two adjacent quantifiers of the same polarity `q` in 5 **G** steps. -/
private theorem g_adj_swap (q : Bool) (x y : ℕ) (A : QBF ℕ) (hxy : x ≠ y)
    (hx : x ∉ qbfBoundVars A) (hy : y ∉ qbfBoundVars A) :
    let F1 := prenexToQBF [(q, x), (q, y)] A
    let F2 := prenexToQBF [(q, y), (q, x)] A
    ∃ π : List (GSequent ℕ), GProof π ∧ ([F1], [F2]) ∈ π ∧ gProofSize π ≤ 16 * (A.size + 4) := by
  have hxA : Disjoint (QBF.var x).freeVars (qbfBoundVars A) := by simpa [QBF.freeVars_var] using hx
  have hyA : Disjoint (QBF.var y).freeVars (qbfBoundVars A) := by simpa [QBF.freeVars_var] using hy
  cases q
  · have h0 : GProof [([A], [A])] := GProof.nil.id A
    have h1 : GProof (([.all y A], [A]) :: _) :=
      h0.allL (by rw [qbfSubst_var_self]; exact List.mem_cons_self) hyA hy
    have h2 : GProof (([.all x (.all y A)], [A]) :: _) :=
      h1.allL (by rw [qbfSubst_var_self]; exact List.mem_cons_self)
        (by simp [QBF.freeVars_var, hxy, hx]) (by simp [hxy, hx])
    have h3 : GProof (([.all x (.all y A)], [.all x A]) :: _) :=
      h2.allR (by rw [qbfSubst_var_self]; exact List.mem_cons_self) hx hx
        (fun F hF => by rw [List.mem_singleton.1 hF]; simp [QBF.freeVars_all]) (by simp)
        (by simp [QBF.freeVars_all])
    have h4 : GProof (([.all x (.all y A)], [.all y (.all x A)]) :: _) :=
      h3.allR (by rw [qbfSubst_var_self]; exact List.mem_cons_self)
        (by simp [hxy.symm, hy]) (by simp [hxy.symm, hy])
        (fun F hF => by rw [List.mem_singleton.1 hF]; simp [QBF.freeVars_all]) (by simp)
        (by simp [QBF.freeVars_all])
    refine ⟨_, h4, List.mem_cons_self, ?_⟩
    simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil,
      QBF.size]
    omega
  · have h0 : GProof [([A], [A])] := GProof.nil.id A
    have h1 : GProof (([A], [.ex x A]) :: _) :=
      h0.exR (by rw [qbfSubst_var_self]; exact List.mem_cons_self) hxA hx
    have h2 : GProof (([A], [.ex y (.ex x A)]) :: _) :=
      h1.exR (by rw [qbfSubst_var_self]; exact List.mem_cons_self)
        (by simp [QBF.freeVars_var, hxy.symm, hy])
        (by simp [hxy.symm, hy])
    have h3 : GProof (([.ex y A], [.ex y (.ex x A)]) :: _) :=
      h2.exL (by rw [qbfSubst_var_self]; exact List.mem_cons_self) hy hy (by simp)
        (fun F hF => by rw [List.mem_singleton.1 hF]; simp [QBF.freeVars_ex])
        (by simp [QBF.freeVars_ex])
    have h4 : GProof (([.ex x (.ex y A)], [.ex y (.ex x A)]) :: _) :=
      h3.exL (by rw [qbfSubst_var_self]; exact List.mem_cons_self)
        (by simp [hxy, hx]) (by simp [hxy, hx]) (by simp)
        (fun F hF => by rw [List.mem_singleton.1 hF]; simp [QBF.freeVars_ex])
        (by simp [QBF.freeVars_ex])
    refine ⟨_, h4, List.mem_cons_self, ?_⟩
    simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil,
      QBF.size]
    omega

/-- Move quantifier `(q, x)` across a homogeneous block `bs_b` of the same polarity `q`
(both forward `((q, x) :: bs_b) → (bs_b ++ [(q, x)])` and backward). -/
theorem g_block_move (q : Bool) (x : ℕ) (bs_b : List (Bool × ℕ)) (A : QBF ℕ)
    (hpol : ∀ p ∈ bs_b, p.1 = q) (hnd : (((q, x) :: bs_b).map Prod.snd).Nodup)
    (hdisj : Disjoint (((q, x) :: bs_b).map Prod.snd).toFinset (qbfBoundVars A)) :
    (∃ π : List (GSequent ℕ), GProof π ∧
      ([prenexToQBF ((q, x) :: bs_b) A], [prenexToQBF (bs_b ++ [(q, x)]) A]) ∈ π ∧
      gProofSize π ≤ 32 * (bs_b.length + 1) * (bs_b.length + A.size + 4)) ∧
    (∃ π : List (GSequent ℕ), GProof π ∧
      ([prenexToQBF (bs_b ++ [(q, x)]) A], [prenexToQBF ((q, x) :: bs_b) A]) ∈ π ∧
      gProofSize π ≤ 32 * (bs_b.length + 1) * (bs_b.length + A.size + 4)) := by
  induction bs_b with
  | nil =>
    have hp : GProof [([prenexToQBF [(q, x)] A], [prenexToQBF [(q, x)] A])] :=
      GProof.nil.id (prenexToQBF [(q, x)] A)
    have hsz : gProofSize [([prenexToQBF [(q, x)] A], [prenexToQBF [(q, x)] A])] ≤
        32 * (0 + 1) * (0 + A.size + 4) := by
      simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, qbfSize_prenexToQBF, List.length_singleton]; omega
    exact ⟨⟨_, hp, List.mem_cons_self, hsz⟩, ⟨_, hp, List.mem_cons_self, hsz⟩⟩
  | cons p rest ih =>
    rcases p with ⟨qp, y⟩
    have hqp : qp = q := hpol (qp, y) List.mem_cons_self
    rcases hqp.symm with rfl
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or, List.toFinset_cons,
      Finset.disjoint_insert_left] at hnd hdisj
    have hnd_r : (((q, x) :: rest).map Prod.snd).Nodup := by
      simp only [List.map_cons, List.nodup_cons]; exact ⟨hnd.1.2, hnd.2.2⟩
    have hdisj_r : Disjoint (((q, x) :: rest).map Prod.snd).toFinset (qbfBoundVars A) := by
      simp only [List.map_cons, List.toFinset_cons, Finset.disjoint_insert_left]
      exact ⟨hdisj.1, hdisj.2.2⟩
    obtain ⟨⟨πf, hpf, hmf, hszf⟩, ⟨πb, hpb, hmb, hszb⟩⟩ :=
      ih (fun r hr => hpol r (List.mem_cons_of_mem _ hr)) hnd_r hdisj_r
    set R := prenexToQBF rest A
    have hx_not_R : x ∉ qbfBoundVars R := by
      simp only [R, qbfBoundVars_prenexToQBF, Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨hnd.1.2, hdisj.1⟩
    have hy_not_R : y ∉ qbfBoundVars R := by
      simp only [R, qbfBoundVars_prenexToQBF, Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨hnd.2.1, hdisj.2.1⟩
    have hRsz : R.size = rest.length + A.size := qbfSize_prenexToQBF rest A
    have hdisj_y : Disjoint ([(q, y)].map Prod.snd).toFinset
        (qbfBoundVars (prenexToQBF ((q, x) :: rest) A) ∪
          qbfBoundVars (prenexToQBF (rest ++ [(q, x)]) A)) := by
      refine Finset.disjoint_left.2 fun w hw hmem => ?_
      simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hw
      subst hw
      simp only [Finset.mem_union, qbfBoundVars_prenexToQBF, List.map_cons, List.map_append,
        List.map_nil, List.mem_toFinset, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with ((h | h) | h) | ((h | h) | h)
      · exact hnd.1.1 h.symm
      · exact hnd.2.1 h
      · exact hdisj.2.1 h
      · exact hnd.2.1 h
      · exact hnd.1.1 h.symm
      · exact hdisj.2.1 h
    have hdisj_y' : Disjoint ([(q, y)].map Prod.snd).toFinset
        (qbfBoundVars (prenexToQBF (rest ++ [(q, x)]) A) ∪
          qbfBoundVars (prenexToQBF ((q, x) :: rest) A)) := by
      rwa [Finset.union_comm]
    obtain ⟨πfl, hpfl, hmfl, hszfl⟩ :=
      g_lift_prefix_ctx [(q, y)] hpf hmf (by simp) hdisj_y (by simp) (by simp)
    obtain ⟨πbl, hpbl, hmbl, hszbl⟩ :=
      g_lift_prefix_ctx [(q, y)] hpb hmb (by simp) hdisj_y' (by simp) (by simp)
    obtain ⟨πs1, hps1, hms1, hszs1⟩ := g_adj_swap q x y R hnd.1.1 hx_not_R hy_not_R
    obtain ⟨πs2, hps2, hms2, hszs2⟩ := g_adj_swap q y x R (Ne.symm hnd.1.1) hy_not_R hx_not_R
    have h1_eq : prenexToQBF [(q, x), (q, y)] R = prenexToQBF ((q, x) :: (q, y) :: rest) A := by
      cases q <;> rfl
    have h2_eq : prenexToQBF [(q, y), (q, x)] R =
        prenexToQBF [(q, y)] (prenexToQBF ((q, x) :: rest) A) := by cases q <;> rfl
    have h3_eq : prenexToQBF [(q, y)] (prenexToQBF (rest ++ [(q, x)]) A) =
        prenexToQBF (((q, y) :: rest) ++ [(q, x)]) A := by cases q <;> rfl
    rw [h1_eq, h2_eq] at hms1 hms2
    rw [h3_eq] at hmfl hmbl
    constructor
    · have happ : GProof (πs1 ++ πfl) := hpfl.append hps1
      have hcut : GProof (([prenexToQBF ((q, x) :: (q, y) :: rest) A],
          [prenexToQBF (((q, y) :: rest) ++ [(q, x)]) A]) :: (πs1 ++ πfl)) := by
        have hc := happ.cut (Γ := [prenexToQBF ((q, x) :: (q, y) :: rest) A]) (Λ := []) (Ψ := [])
          (Δ := [prenexToQBF (((q, y) :: rest) ++ [(q, x)]) A])
          (A := prenexToQBF [(q, y)] (prenexToQBF ((q, x) :: rest) A))
          (List.mem_append_left _ hms1) (List.mem_append_right _ hmfl)
        simpa only [List.append_nil, List.nil_append] using hc
      refine ⟨_, hcut, List.mem_cons_self, ?_⟩
      rw [gProofSize_cons_qt]
      have hApp : gProofSize (πs1 ++ πfl) ≤ gProofSize πs1 + gProofSize πfl := by
        have := gProofSize_append_qt πfl πs1; omega
      simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        qbfSize_prenexToQBF, List.length_cons, List.length_append, List.length_nil, hRsz]
        at hszfl hszs1 hszf ⊢
      nlinarith
    · have happ : GProof (πbl ++ πs2) := hps2.append hpbl
      have hcut : GProof (([prenexToQBF (((q, y) :: rest) ++ [(q, x)]) A],
          [prenexToQBF ((q, x) :: (q, y) :: rest) A]) :: (πbl ++ πs2)) := by
        have hc := happ.cut (Γ := [prenexToQBF (((q, y) :: rest) ++ [(q, x)]) A]) (Λ := [])
          (Ψ := []) (Δ := [prenexToQBF ((q, x) :: (q, y) :: rest) A])
          (A := prenexToQBF [(q, y)] (prenexToQBF ((q, x) :: rest) A))
          (List.mem_append_left _ hmbl) (List.mem_append_right _ hms2)
        simpa only [List.append_nil, List.nil_append] using hc
      refine ⟨_, hcut, List.mem_cons_self, ?_⟩
      rw [gProofSize_cons_qt]
      have hApp : gProofSize (πbl ++ πs2) ≤ gProofSize πbl + gProofSize πs2 := by
        have := gProofSize_append_qt πs2 πbl; omega
      simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        qbfSize_prenexToQBF, List.length_cons, List.length_append, List.length_nil, hRsz]
        at hszbl hszs2 hszb ⊢
      nlinarith

theorem qbfSubst_prenexToQBF_of_notMem (bs : List (Bool × ℕ)) (x : ℕ) (B A : QBF ℕ)
    (hx : x ∉ bs.map Prod.snd) :
    qbfSubst x B (prenexToQBF bs A) = prenexToQBF bs (qbfSubst x B A) := by
  induction bs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨q, y⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    have hyx : y ≠ x := Ne.symm hx.1
    cases q <;> simp [hyx, ih hx.2]

theorem qbfBoundVars_subst_qf (x : ℕ) (B A : QBF ℕ)
    (hB : qbfBoundVars B = ∅) (hA : qbfBoundVars A = ∅) :
    qbfBoundVars (qbfSubst x B A) = ∅ := by
  induction A with
  | var v => simp only [qbfSubst_var]; split_ifs <;> [exact hB; rfl]
  | top | bot => rfl
  | not A ih => exact ih hA
  | and A₁ A₂ ih1 ih2 | or A₁ A₂ ih1 ih2 =>
    simp only [qbfBoundVars_and, qbfBoundVars_or, Finset.union_eq_empty] at hA
    simp [ih1 hA.1, ih2 hA.2]
  | ex _ _ _ | all _ _ _ => simp at hA

theorem qbfSize_subst_le (x : ℕ) (B A : QBF ℕ) :
    (qbfSubst x B A).size ≤ A.size * B.size := by
  have hB1 : 1 ≤ B.size := qbfSize_pos_g B
  induction A with
  | var v => simp only [qbfSubst_var, QBF.size]; split_ifs <;> [omega; (simp [QBF.size]; omega)]
  | top | bot => simp [QBF.size]; omega
  | not A ih => simp only [qbfSubst_not, QBF.size]; nlinarith
  | and A₁ A₂ ih1 ih2 | or A₁ A₂ ih1 ih2 =>
    simp only [qbfSubst_and, qbfSubst_or, QBF.size]; nlinarith
  | ex y A ih | all y A ih =>
    simp only [qbfSubst_ex, qbfSubst_all, QBF.size]
    split_ifs <;> simp only [QBF.size] <;> nlinarith

theorem qbfSubst_cnfToQBF (x : ℕ) (B : QBF ℕ) (φ : CNF ℕ) :
    qbfSubst x B (cnfToQBF φ) =
      (φ.map (fun C => qbfSubst x B (clauseToQBF C))).foldr QBF.and .top := by
  induction φ with
  | nil => rfl
  | cons C rest ih => simp only [cnfToQBF_cons, qbfSubst_and, List.map_cons, List.foldr_cons, ih]

theorem prenex_split_block (q : Bool) (x : ℕ) (bs : List (Bool × ℕ)) (hmem : (q, x) ∈ bs) :
    ∃ bs₁ bs_b bs₂,
      bs = bs₁ ++ (q, x) :: (bs_b ++ bs₂) ∧
      (∀ p ∈ bs_b, p.1 = q) ∧
      (bs₂ = [] ∨ ∃ u bs₂', bs₂ = (!q, u) :: bs₂') := by
  obtain ⟨bs₁, tail, hsp⟩ := List.append_of_mem hmem
  have htake : ∀ ts : List (Bool × ℕ),
      ∃ b₁ b₂, ts = b₁ ++ b₂ ∧ (∀ p ∈ b₁, p.1 = q) ∧
        (b₂ = [] ∨ ∃ u b₂', b₂ = (!q, u) :: b₂') := by
    intro ts
    induction ts with
    | nil => exact ⟨[], [], rfl, by simp, Or.inl rfl⟩
    | cons p rs ih =>
      rcases p with ⟨qp, v⟩
      by_cases hqp : qp = q
      · rcases hqp with rfl
        obtain ⟨b₁, b₂, heq, h1, h2⟩ := ih
        refine ⟨(qp, v) :: b₁, b₂, by simp [heq], fun r hr => ?_, h2⟩
        rcases List.mem_cons.1 hr with rfl | hr'
        · rfl
        · exact h1 r hr'
      · have hne : qp = !q := by cases q <;> cases qp <;> simp_all
        subst hne
        exact ⟨[], (!q, v) :: rs, rfl, by simp, Or.inr ⟨v, rs, rfl⟩⟩
  obtain ⟨bs_b, bs₂, heq, h1, h2⟩ := htake tail
  exact ⟨bs₁, bs_b, bs₂, by rw [hsp, heq], h1, h2⟩

theorem g_lit_in_subst_clause (x : ℕ) (B : QBF ℕ) (C : Clause ℕ) {k : Literal ℕ}
    (hk : k ∈ C) :
    ∃ π : List (GSequent ℕ), GProof π ∧
      ([qbfSubst x B (litToQBF k)], [qbfSubst x B (clauseToQBF C)]) ∈ π ∧
      gProofSize π ≤ 16 * (C.length + 1) ^ 2 * (B.size + 2) := by
  have hB1 : 1 ≤ B.size := qbfSize_pos_g B
  induction C with
  | nil => simp at hk
  | cons r rest ih =>
    have hsz_k : (qbfSubst x B (litToQBF k)).size ≤ 2 * B.size :=
      (qbfSize_subst_le x B (litToQBF k)).trans (Nat.mul_le_mul_right _ (qbfSize_litToQBF_le k))
    have hsz_r : (qbfSubst x B (litToQBF r)).size ≤ 2 * B.size :=
      (qbfSize_subst_le x B (litToQBF r)).trans (Nat.mul_le_mul_right _ (qbfSize_litToQBF_le r))
    have hsz_rest : (qbfSubst x B (clauseToQBF rest)).size ≤ (3 * rest.length + 1) * B.size :=
      (qbfSize_subst_le x B (clauseToQBF rest)).trans
        (Nat.mul_le_mul_right _ (qbfSize_clauseToQBF_le rest))
    rcases List.mem_cons.1 hk with rfl | hkr
    · have hp : GProof [([qbfSubst x B (litToQBF k)], [qbfSubst x B (clauseToQBF (k :: rest))]),
          ([qbfSubst x B (litToQBF k)], [qbfSubst x B (litToQBF k)])] :=
        (GProof.nil.id (qbfSubst x B (litToQBF k))).orR2 List.mem_cons_self
      refine ⟨_, hp, List.mem_cons_self, ?_⟩
      simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil,
        clauseToQBF_cons, qbfSubst_or, QBF.size, List.length_cons]
      nlinarith
    · obtain ⟨π₀, hp₀, hm₀, hsz₀⟩ := ih hkr
      have hp : GProof (([qbfSubst x B (litToQBF k)],
          [qbfSubst x B (clauseToQBF (r :: rest))]) :: π₀) := hp₀.orR1 hm₀
      refine ⟨_, hp, List.mem_cons_self, ?_⟩
      rw [gProofSize_cons_qt]
      simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        clauseToQBF_cons, qbfSubst_or, QBF.size, List.length_cons] at hsz₀ ⊢
      nlinarith

theorem g_clause_weaken_subst (x : ℕ) (B : QBF ℕ) {O K : Clause ℕ}
    (hsub : ∀ k ∈ O, k ∈ K) (hne : ∀ k ∈ O, k.1 ≠ x) :
    ∃ π : List (GSequent ℕ), GProof π ∧
      ([clauseToQBF O], [qbfSubst x B (clauseToQBF K)]) ∈ π ∧
      gProofSize π ≤ 32 * (O.length + K.length + 1) ^ 3 * (B.size + 2) := by
  have hB1 : 1 ≤ B.size := qbfSize_pos_g B
  have hszK : (qbfSubst x B (clauseToQBF K)).size ≤ (3 * K.length + 1) * B.size :=
    (qbfSize_subst_le x B (clauseToQBF K)).trans (Nat.mul_le_mul_right _ (qbfSize_clauseToQBF_le K))
  induction O with
  | nil =>
    have hp : GProof [([.bot], [qbfSubst x B (clauseToQBF K)]), ([.bot], [])] :=
      GProof.nil.botL.subR List.mem_cons_self (List.nil_subset _)
    refine ⟨_, hp, List.mem_cons_self, ?_⟩
    have hle : K.length + 1 ≤ (K.length + 1) ^ 3 := by
      have h1 : 1 ≤ K.length + 1 := Nat.succ_pos _
      have h2 : K.length + 1 ≤ (K.length + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ h1
      exact h2.trans (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ h1)
    simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil,
      QBF.size, List.length_nil, Nat.zero_add]
    nlinarith
  | cons k rest ih =>
    have hk_ne : k.1 ≠ x := hne k List.mem_cons_self
    have hk_eq : qbfSubst x B (litToQBF k) = litToQBF k := by
      rcases k with ⟨v, pol⟩; cases pol <;> simp [litToQBF_eq_ite, hk_ne]
    obtain ⟨π₁, hp₁, hm₁, hsz₁⟩ := g_lit_in_subst_clause x B K (hsub k List.mem_cons_self)
    rw [hk_eq] at hm₁
    obtain ⟨π₂, hp₂, hm₂, hsz₂⟩ := ih (fun r hr => hsub r (List.mem_cons_of_mem _ hr))
      (fun r hr => hne r (List.mem_cons_of_mem _ hr))
    have happ := hp₂.append hp₁
    have h1 : GProof (([clauseToQBF (k :: rest)],
        [qbfSubst x B (clauseToQBF K), qbfSubst x B (clauseToQBF K)]) :: (π₁ ++ π₂)) :=
      happ.orL (List.mem_append_left _ hm₁) (List.mem_append_right _ hm₂)
    have h2 : GProof (([clauseToQBF (k :: rest)], [qbfSubst x B (clauseToQBF K)]) ::
        ([clauseToQBF (k :: rest)],
          [qbfSubst x B (clauseToQBF K), qbfSubst x B (clauseToQBF K)]) :: (π₁ ++ π₂)) :=
      h1.subR List.mem_cons_self (fun A hA => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.elim id id)
    refine ⟨_, h2, List.mem_cons_self, ?_⟩
    have hApp : gProofSize (π₁ ++ π₂) ≤ gProofSize π₁ + gProofSize π₂ := by
      have := gProofSize_append_qt π₂ π₁; omega
    rw [gProofSize_cons_qt, gProofSize_cons_qt]
    have hszO := qbfSize_clauseToQBF_le (k :: rest)
    have hsq : (K.length + 1) ^ 2 ≤ (rest.length + K.length + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hcub : (rest.length + 1 + K.length + 1) ^ 3 =
        (rest.length + K.length + 1) ^ 3 + 3 * (rest.length + K.length + 1) ^ 2 +
          3 * (rest.length + K.length + 1) + 1 := by ring
    simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_cons] at hszO hsz₂ ⊢
    nlinarith

/-- For `B := if b then .or (.var x) Bf else .and (.var x) (.not Bf)`, derive
`([clauseToQBF K], [qbfSubst x B (clauseToQBF K), Bf])`. -/
theorem g_clause_to_subst_or_flip (x : ℕ) (b : Bool) (Bf : QBF ℕ) (K : Clause ℕ) :
    let B := if b then .or (.var x) Bf else .and (.var x) (.not Bf)
    ∃ π : List (GSequent ℕ), GProof π ∧
      ([clauseToQBF K], [qbfSubst x B (clauseToQBF K), Bf]) ∈ π ∧
      gProofSize π ≤ 48 * (K.length + 1) ^ 2 * (Bf.size + 4) := by
  intro B
  have hBf1 : 1 ≤ Bf.size := qbfSize_pos_g Bf
  have hBsz : B.size ≤ Bf.size + 3 := by cases b <;> simp [B, QBF.size] <;> omega
  have hlit : ∀ k : Literal ℕ,
      ∃ π : List (GSequent ℕ), GProof π ∧
        ([litToQBF k], [qbfSubst x B (litToQBF k), Bf]) ∈ π ∧
        gProofSize π ≤ 24 * (Bf.size + 4) := by
    intro k
    rcases k with ⟨v, pol⟩
    by_cases hvx : v = x
    · subst hvx
      cases b <;> cases pol
      · have h1 : GProof (([.and (.var v) (.not Bf)], [.var v]) :: ([.var v], [.var v]) :: []) :=
          (GProof.nil.id (.var v)).andL2 List.mem_cons_self
        have h2 : GProof (([.not (.var v), .and (.var v) (.not Bf)], []) :: _) :=
          h1.negL List.mem_cons_self
        have h3 : GProof (([.and (.var v) (.not Bf), .not (.var v)], []) :: _) :=
          h2.subL List.mem_cons_self (fun A hA => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.symm)
        have h4 : GProof (([.not (.var v)], [.not (.and (.var v) (.not Bf))]) :: _) :=
          h3.negR List.mem_cons_self
        have h5 : GProof (([.not (.var v)], [.not (.and (.var v) (.not Bf)), Bf]) :: _) :=
          h4.subR List.mem_cons_self (fun A hA => by
            rw [List.mem_singleton.1 hA]; exact List.mem_cons_self)
        refine ⟨_, h5, by simp [B, litToQBF_eq_ite], ?_⟩
        simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil,
          List.sum_cons,
          List.sum_nil, QBF.size]
        omega
      · have h1 : GProof (([], [.not Bf, Bf]) :: ([Bf], [Bf]) :: []) :=
          (GProof.nil.id Bf).negR List.mem_cons_self
        have h2 : GProof (([.var v], [.var v]) :: ([], [.not Bf, Bf]) :: ([Bf], [Bf]) :: []) :=
          h1.id (.var v)
        have h3 : GProof (([.var v], [.and (.var v) (.not Bf), Bf]) ::
            ([.var v], [.var v]) :: ([], [.not Bf, Bf]) :: ([Bf], [Bf]) :: []) := by
          have ha := h2.andR (Γ := [.var v]) (Λ := []) (Ψ := []) (Δ := [Bf])
            List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
          simpa only [List.append_nil, List.nil_append] using ha
        refine ⟨_, h3, by simp [B, litToQBF_eq_ite], ?_⟩
        simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil,
          List.sum_cons,
          List.sum_nil, QBF.size]
        omega
      · have h0 : GProof [([Bf], [Bf]), ([.var v], [.var v])] := (GProof.nil.id (.var v)).id Bf
        have h1 : GProof (([.or (.var v) Bf], [.var v, Bf]) :: _) :=
          h0.orL (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
        have h2 : GProof (([.not (.var v), .or (.var v) Bf], [Bf]) :: _) :=
          h1.negL List.mem_cons_self
        have h3 : GProof (([.or (.var v) Bf, .not (.var v)], [Bf]) :: _) :=
          h2.subL List.mem_cons_self (fun A hA => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.symm)
        have h4 : GProof (([.not (.var v)], [.not (.or (.var v) Bf), Bf]) :: _) :=
          h3.negR List.mem_cons_self
        refine ⟨_, h4, by simp [B, litToQBF_eq_ite], ?_⟩
        simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil,
          List.sum_cons,
          List.sum_nil, QBF.size]
        omega
      · have h1 : GProof (([.var v], [.or (.var v) Bf]) :: ([.var v], [.var v]) :: []) :=
          (GProof.nil.id (.var v)).orR2 List.mem_cons_self
        have h2 : GProof (([.var v], [.or (.var v) Bf, Bf]) :: _) :=
          h1.subR List.mem_cons_self (fun A hA => by
            rw [List.mem_singleton.1 hA]; exact List.mem_cons_self)
        refine ⟨_, h2, by simp [B, litToQBF_eq_ite], ?_⟩
        simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil,
          List.sum_cons,
          List.sum_nil, QBF.size]
        omega
    · have hsub : qbfSubst x B (litToQBF (v, pol)) = litToQBF (v, pol) := by
        cases pol <;> simp [litToQBF_eq_ite, hvx]
      have h1 : GProof (([litToQBF (v, pol)], [litToQBF (v, pol), Bf]) ::
          ([litToQBF (v, pol)], [litToQBF (v, pol)]) :: []) :=
        (GProof.nil.id (litToQBF (v, pol))).subR List.mem_cons_self (fun A hA => by
          rw [List.mem_singleton.1 hA]; exact List.mem_cons_self)
      refine ⟨_, h1, by rw [hsub]; exact List.mem_cons_self, ?_⟩
      have := qbfSize_litToQBF_le (v, pol)
      simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]
      omega
  induction K with
  | nil =>
    have hp : GProof [([.bot], [.bot, Bf]), ([.bot], [])] :=
      GProof.nil.botL.subR List.mem_cons_self (List.nil_subset _)
    refine ⟨_, hp, List.mem_cons_self, ?_⟩
    simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil,
      QBF.size, List.length_nil]
    nlinarith
  | cons k rest ih =>
    obtain ⟨π₁, hp₁, hm₁, hsz₁⟩ := hlit k
    obtain ⟨π₂, hp₂, hm₂, hsz₂⟩ := ih
    let πA : List (GSequent ℕ) :=
      ([litToQBF k], [qbfSubst x B (clauseToQBF (k :: rest)), Bf]) :: π₁
    let πB : List (GSequent ℕ) :=
      ([clauseToQBF rest], [qbfSubst x B (clauseToQBF (k :: rest)), Bf]) :: π₂
    have ha1 : GProof πA := hp₁.orR2 hm₁
    have ha2 : GProof πB := hp₂.orR1 hm₂
    have happ : GProof (πA ++ πB) := ha2.append ha1
    have h3 : GProof (([clauseToQBF (k :: rest)],
        [qbfSubst x B (clauseToQBF (k :: rest)), Bf,
          qbfSubst x B (clauseToQBF (k :: rest)), Bf]) :: (πA ++ πB)) :=
      happ.orL (List.mem_append_left _ List.mem_cons_self)
        (List.mem_append_right _ List.mem_cons_self)
    have h4 : GProof (([clauseToQBF (k :: rest)],
        [qbfSubst x B (clauseToQBF (k :: rest)), Bf]) ::
        ([clauseToQBF (k :: rest)],
          [qbfSubst x B (clauseToQBF (k :: rest)), Bf,
            qbfSubst x B (clauseToQBF (k :: rest)), Bf]) :: (πA ++ πB)) :=
      h3.subR List.mem_cons_self (fun A hA => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢
        rcases hA with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact Or.inr rfl)
    refine ⟨_, h4, List.mem_cons_self, ?_⟩
    have hApp : gProofSize (πA ++ πB) ≤ gProofSize πA + gProofSize πB := by
      have := gProofSize_append_qt πB πA; omega
    rw [gProofSize_cons_qt, gProofSize_cons_qt]
    refine (Nat.add_le_add_left (Nat.add_le_add_left hApp _) _).trans ?_
    dsimp only [πA, πB]
    have hszk := qbfSize_litToQBF_le k
    have hszr := qbfSize_clauseToQBF_le rest
    have hszsr : (qbfSubst x B (clauseToQBF (k :: rest))).size ≤
        (3 * (k :: rest).length + 1) * (Bf.size + 3) :=
      (qbfSize_subst_le x B (clauseToQBF (k :: rest))).trans
        (Nat.mul_le_mul (qbfSize_clauseToQBF_le (k :: rest)) hBsz)
    simp only [gProofSize_cons_qt, gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, clauseToQBF_cons, QBF.size, List.length_cons] at hsz₂ hszsr ⊢
    nlinarith

/-- For `B_const := if b then .bot else .top` (making `u = (v, b)` false), if `u.negate ∉ K` and
every `k ∈ K` satisfies `k = u ∨ k ∈ K'`, derive
`([qbfSubst v B_const (clauseToQBF K)], [clauseToQBF K'])`. -/
theorem g_subst_const_clause (u : Literal ℕ) {K K' : Clause ℕ}
    (hnoNeg : u.negate ∉ K) (hsub : ∀ k ∈ K, k = u ∨ k ∈ K') :
    let Bc := if u.2 then QBF.bot else QBF.top
    ∃ π : List (GSequent ℕ), GProof π ∧
      ([qbfSubst u.1 Bc (clauseToQBF K)], [clauseToQBF K']) ∈ π ∧
      gProofSize π ≤ 48 * (K.length + K'.length + 1) ^ 3 := by
  intro Bc
  have hBsz : Bc.size = 1 := by dsimp only [Bc]; cases u.2 <;> rfl
  have hlit_in : ∀ (C : Clause ℕ) (k : Literal ℕ), k ∈ C →
      ∃ π : List (GSequent ℕ), GProof π ∧ ([litToQBF k], [clauseToQBF C]) ∈ π ∧
        gProofSize π ≤ 8 * (C.length + 1) ^ 2 := by
    intro C k hk
    induction C with
    | nil => simp at hk
    | cons r rest ihr =>
      have hszr := qbfSize_clauseToQBF_le rest
      have hszk := qbfSize_litToQBF_le k
      have hszr0 := qbfSize_litToQBF_le r
      rcases List.mem_cons.1 hk with rfl | hkr
      · have hp : GProof [([litToQBF k], [clauseToQBF (k :: rest)]),
            ([litToQBF k], [litToQBF k])] :=
          (GProof.nil.id (litToQBF k)).orR2 List.mem_cons_self
        refine ⟨_, hp, List.mem_cons_self, ?_⟩
        simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil,
          List.sum_cons,
          List.sum_nil, clauseToQBF_cons, QBF.size, List.length_cons]
        nlinarith
      · obtain ⟨π₀, hp₀, hm₀, hsz₀⟩ := ihr hkr
        have hp : GProof (([litToQBF k], [clauseToQBF (r :: rest)]) :: π₀) := hp₀.orR1 hm₀
        refine ⟨_, hp, List.mem_cons_self, ?_⟩
        rw [gProofSize_cons_qt]
        simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          clauseToQBF_cons, QBF.size, List.length_cons] at hsz₀ ⊢
        nlinarith
  have hfalse_u : ∃ π : List (GSequent ℕ), GProof π ∧ ([qbfSubst u.1 Bc (litToQBF u)], []) ∈ π ∧
      gProofSize π ≤ 16 := by
    rcases u with ⟨v, b⟩
    cases b
    · have hp : GProof (V := ℕ) [([.not .top], []), ([], [.top])] :=
        GProof.nil.topR.negL List.mem_cons_self
      refine ⟨_, hp, by simp [Bc, litToQBF_eq_ite], ?_⟩
      simp [gProofSize_eq_sum, gSequentSize_eq_sum, QBF.size]
    · have hp : GProof (V := ℕ) [([.bot], [])] := GProof.nil.botL
      refine ⟨_, hp, by simp [Bc, litToQBF_eq_ite], ?_⟩
      simp [gProofSize_eq_sum, gSequentSize_eq_sum, QBF.size]
  induction K with
  | nil =>
    have hp : GProof [([.bot], [clauseToQBF K']), ([.bot], [])] :=
      GProof.nil.botL.subR List.mem_cons_self (List.nil_subset _)
    refine ⟨_, hp, List.mem_cons_self, ?_⟩
    have hle : K'.length + 1 ≤ (K'.length + 1) ^ 3 := by
      have h1 : 1 ≤ K'.length + 1 := Nat.succ_pos _
      have h2 : K'.length + 1 ≤ (K'.length + 1) ^ 2 := by
        rw [sq]; exact Nat.le_mul_of_pos_right _ h1
      exact h2.trans (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ h1)
    have := qbfSize_clauseToQBF_le K'
    simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil,
      QBF.size, List.length_nil, Nat.zero_add]
    omega
  | cons k rest ih =>
    obtain ⟨πr, hpr, hmr, hszr⟩ := ih (fun h => hnoNeg (List.mem_cons_of_mem _ h))
      (fun r hr => hsub r (List.mem_cons_of_mem _ hr))
    have hk_step : ∃ π₁ : List (GSequent ℕ), GProof π₁ ∧
        ([qbfSubst u.1 Bc (litToQBF k)], [clauseToQBF K']) ∈ π₁ ∧
        gProofSize π₁ ≤ 24 * (K'.length + 1) ^ 2 := by
      rcases hsub k List.mem_cons_self with rfl | hkK'
      · obtain ⟨πf, hpf, hmf, hszf⟩ := hfalse_u
        have h1 : GProof (([qbfSubst k.1 Bc (litToQBF k)], [clauseToQBF K']) :: πf) :=
          hpf.subR hmf (List.nil_subset _)
        refine ⟨_, h1, List.mem_cons_self, ?_⟩
        rw [gProofSize_cons_qt]
        have hszk : (qbfSubst k.1 Bc (litToQBF k)).size ≤ 2 :=
          (qbfSize_subst_le k.1 Bc (litToQBF k)).trans
            (by rw [hBsz, mul_one]; exact qbfSize_litToQBF_le k)
        have := qbfSize_clauseToQBF_le K'
        simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        nlinarith
      · by_cases hku : k = u
        · subst hku
          obtain ⟨πf, hpf, hmf, hszf⟩ := hfalse_u
          have h1 : GProof (([qbfSubst k.1 Bc (litToQBF k)], [clauseToQBF K']) :: πf) :=
            hpf.subR hmf (List.nil_subset _)
          refine ⟨_, h1, List.mem_cons_self, ?_⟩
          rw [gProofSize_cons_qt]
          have hszk : (qbfSubst k.1 Bc (litToQBF k)).size ≤ 2 :=
            (qbfSize_subst_le k.1 Bc (litToQBF k)).trans
              (by rw [hBsz, mul_one]; exact qbfSize_litToQBF_le k)
          have := qbfSize_clauseToQBF_le K'
          simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          nlinarith
        · have hne : k.1 ≠ u.1 := by
            intro heq
            rcases k with ⟨kv, kb⟩; rcases u with ⟨uv, ub⟩
            simp only at heq; subst heq
            cases kb <;> cases ub
            · exact hku rfl
            · exact hnoNeg List.mem_cons_self
            · exact hnoNeg List.mem_cons_self
            · exact hku rfl
          have hsub_eq : qbfSubst u.1 Bc (litToQBF k) = litToQBF k := by
            rcases k with ⟨kv, kb⟩; cases kb <;> simp [litToQBF_eq_ite, hne]
          obtain ⟨πw, hpw, hmw, hszw⟩ := hlit_in K' k hkK'
          refine ⟨πw, hpw, by rwa [hsub_eq], by omega⟩
    obtain ⟨π₁, hp₁, hm₁, hsz₁⟩ := hk_step
    have happ := hpr.append hp₁
    have h1 : GProof (([qbfSubst u.1 Bc (clauseToQBF (k :: rest))],
        [clauseToQBF K', clauseToQBF K']) :: (π₁ ++ πr)) :=
      happ.orL (List.mem_append_left _ hm₁) (List.mem_append_right _ hmr)
    have h2 : GProof (([qbfSubst u.1 Bc (clauseToQBF (k :: rest))], [clauseToQBF K']) ::
        ([qbfSubst u.1 Bc (clauseToQBF (k :: rest))], [clauseToQBF K', clauseToQBF K']) ::
          (π₁ ++ πr)) :=
      h1.subR List.mem_cons_self (fun A hA => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hA ⊢; exact hA.elim id id)
    refine ⟨_, h2, List.mem_cons_self, ?_⟩
    have hApp : gProofSize (π₁ ++ πr) ≤ gProofSize π₁ + gProofSize πr := by
      have := gProofSize_append_qt πr π₁; omega
    rw [gProofSize_cons_qt, gProofSize_cons_qt]
    have hszC : (qbfSubst u.1 Bc (clauseToQBF (k :: rest))).size ≤ 3 * (rest.length + 1) + 1 := by
      have h1 := qbfSize_subst_le u.1 Bc (clauseToQBF (k :: rest))
      have h2 := qbfSize_clauseToQBF_le (k :: rest)
      rw [hBsz, mul_one] at h1
      simp only [List.length_cons] at h2
      omega
    have hsq : (K'.length + 1) ^ 2 ≤ (rest.length + K'.length + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hcub : (rest.length + 1 + K'.length + 1) ^ 3 =
        (rest.length + K'.length + 1) ^ 3 + 3 * (rest.length + K'.length + 1) ^ 2 +
          3 * (rest.length + K'.length + 1) + 1 := by ring
    have := qbfSize_clauseToQBF_le K'
    simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_cons] at hszr ⊢
    nlinarith

/-- Step `shrinkPrefix` in **G**. -/
theorem g_step_shrink (bs bs' : List (Bool × ℕ)) (A : QBF ℕ)
    (hsub : bs'.Sublist bs) (hnd : (bs.map Prod.snd).Nodup) (hqf : qbfBoundVars A = ∅)
    (hdrop : ∀ p ∈ bs, p ∉ bs' → p.2 ∉ A.freeVars) :
    ∃ π : List (GSequent ℕ), GProof π ∧
      ([prenexToQBF bs' A], [prenexToQBF bs A]) ∈ π ∧
      gProofSize π ≤ 16 * (bs.length + 1) * (bs.length + A.size + 4) := by
  induction hsub with
  | slnil =>
    have hp : GProof [([A], [A])] := GProof.nil.id A
    refine ⟨_, hp, List.mem_cons_self, ?_⟩
    simp only [gProofSize_eq_sum, gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil,
      List.length_nil]
    omega
  | @cons l₁ l₂ p hsub ih =>
    rcases p with ⟨q, x⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hx_not_l₁ : x ∉ l₁.map Prod.snd := fun h =>
      hnd.1 ((List.Sublist.map Prod.snd hsub).subset h)
    have hx_drop : x ∉ A.freeVars :=
      hdrop (q, x) List.mem_cons_self (fun h => hx_not_l₁ (List.mem_map.2 ⟨(q, x), h, rfl⟩))
    obtain ⟨π₀, hp₀, hm₀, hsz₀⟩ := ih hnd.2 fun r hr hr' =>
      hdrop r (List.mem_cons_of_mem _ hr) hr'
    set P1 := prenexToQBF l₁ A
    set P2 := prenexToQBF l₂ A
    have hx_not_b2 : x ∉ qbfBoundVars P2 := by
      simp [P2, qbfBoundVars_prenexToQBF, hqf, hnd.1]
    have hx_not_f1 : x ∉ P1.freeVars := by simp [P1, qbfFreeVars_prenexToQBF, hx_drop]
    have hx_not_f2 : x ∉ P2.freeVars := by simp [P2, qbfFreeVars_prenexToQBF, hx_drop]
    have hP1sz : P1.size ≤ l₂.length + A.size := by
      rw [qbfSize_prenexToQBF]; have := hsub.length_le; omega
    have hP2sz : P2.size = l₂.length + A.size := qbfSize_prenexToQBF l₂ A
    cases q
    · have h1 : GProof (([P1], [.all x P2]) :: π₀) :=
        hp₀.allR (by rwa [qbfSubst_var_self]) hx_not_b2 hx_not_b2
          (fun F hF => by rw [List.mem_singleton.1 hF]; exact hx_not_f1)
          (by simp) (by simp [QBF.freeVars_all])
      refine ⟨_, h1, List.mem_cons_self, ?_⟩
      rw [gProofSize_cons_qt]
      simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        QBF.size, List.length_cons, hP2sz] at hsz₀ ⊢
      nlinarith
    · have h1 : GProof (([P1], [.ex x P2]) :: π₀) :=
        hp₀.exR (B := .bot) (by rwa [qbfSubst_of_notMem_freeVars hx_not_f2]) (by simp) hx_not_b2
      refine ⟨_, h1, List.mem_cons_self, ?_⟩
      rw [gProofSize_cons_qt]
      simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        QBF.size, List.length_cons, hP2sz] at hsz₀ ⊢
      nlinarith
  | @cons_cons l₁ l₂ p hsub ih =>
    rcases p with ⟨q, x⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hx_not_l₁ : x ∉ l₁.map Prod.snd := fun h =>
      hnd.1 ((List.Sublist.map Prod.snd hsub).subset h)
    obtain ⟨π₀, hp₀, hm₀, hsz₀⟩ := ih hnd.2 fun r hr hr' =>
      hdrop r (List.mem_cons_of_mem _ hr) (fun h => by
        rcases List.mem_cons.1 h with rfl | h'
        · exact hnd.1 (List.mem_map.2 ⟨(q, x), hr, rfl⟩)
        · exact hr' h')
    have hdisj : Disjoint ([(q, x)].map Prod.snd).toFinset
        (qbfBoundVars (prenexToQBF l₁ A) ∪ qbfBoundVars (prenexToQBF l₂ A)) := by
      simp [qbfBoundVars_prenexToQBF, hqf, hx_not_l₁, hnd.1]
    obtain ⟨π₁, hp₁, hm₁, hsz₁⟩ :=
      g_lift_prefix_ctx [(q, x)] hp₀ hm₀ (by simp) hdisj (by simp) (by simp)
    have hm₁' : ([prenexToQBF ((q, x) :: l₁) A], [prenexToQBF ((q, x) :: l₂) A]) ∈ π₁ := by
      cases q <;> exact hm₁
    refine ⟨π₁, hp₁, hm₁', ?_⟩
    have hP1sz : (prenexToQBF l₁ A).size ≤ l₂.length + A.size := by
      rw [qbfSize_prenexToQBF]; have := hsub.length_le; omega
    have hP2sz : (prenexToQBF l₂ A).size = l₂.length + A.size := qbfSize_prenexToQBF l₂ A
    simp only [List.length_cons, List.length_nil, List.map_nil, List.sum_nil, hP2sz]
      at hsz₀ hsz₁ ⊢
    nlinarith

/-- Base case: `([], [prenexToQBF P.binders .top])` has a **G** proof of size
`O((P.binders.length + 1)^2)`. -/
theorem g_prenex_top (bs : List (Bool × ℕ)) (hnd : (bs.map Prod.snd).Nodup) :
    ∃ π : List (GSequent ℕ), GProof π ∧ ([], [prenexToQBF bs .top]) ∈ π ∧
      gProofSize π ≤ 8 * (bs.length + 1) ^ 2 := by
  induction bs with
  | nil =>
    refine ⟨[([], [.top])], GProof.nil.topR, List.mem_cons_self, ?_⟩
    simp [gProofSize_eq_sum, gSequentSize_eq_sum, QBF.size]
  | cons p rest ih =>
    rcases p with ⟨q, x⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨π₀, hp₀, hm₀, hsz₀⟩ := ih hnd.2
    set P := prenexToQBF rest .top
    have hx_b : x ∉ qbfBoundVars P := by simp [P, qbfBoundVars_prenexToQBF, hnd.1]
    have hx_f : x ∉ P.freeVars := by simp [P, qbfFreeVars_prenexToQBF]
    have hPsz : P.size = rest.length + 1 := by simp [P, qbfSize_prenexToQBF, QBF.size]
    cases q
    · have h1 : GProof (([], [.all x P]) :: π₀) :=
        hp₀.allR (by rwa [qbfSubst_var_self]) hx_b hx_b (by simp) (by simp)
          (by simp [QBF.freeVars_all])
      refine ⟨_, h1, List.mem_cons_self, ?_⟩
      rw [gProofSize_cons_qt]
      simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        QBF.size, List.length_cons, hPsz] at hsz₀ ⊢
      nlinarith
    · have h1 : GProof (([], [.ex x P]) :: π₀) :=
        hp₀.exR (B := .bot) (by rwa [qbfSubst_of_notMem_freeVars hx_f]) (by simp) hx_b
      refine ⟨_, h1, List.mem_cons_self, ?_⟩
      rw [gProofSize_cons_qt]
      simp only [gSequentSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        QBF.size, List.length_cons, hPsz] at hsz₀ ⊢
      nlinarith

end Papers.arxiv_2505_20069
