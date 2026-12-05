module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.SuperGridCoords1D

/-!
# Correctness Specification of `solve1DBinary`

This module proves `solve1DBinary_spec`: whenever a 1D super-grid constraint graph
`(N, origs, eqE, incE, dblE)` admits a positive-integer solution `H : ℕ → ℕ+`, `solve1DBinary`
returns a valid positive-integer solution bounded by `6 * (N + 1) * 2 ^ (3 * N + 2)`.
-/

public section

namespace Papers.arxiv_2504_04639

section SuperGridCoordSolvers1DSpec

private theorem affOffsets_spec (N : ℕ) (eqE incE dblE : List (ℕ × ℕ))
    (heqE : ∀ e ∈ eqE, e.1 < N ∧ e.2 < N)
    (hincE : ∀ e ∈ incE, e.1 < N ∧ e.2 < N)
    (hdblE : ∀ e ∈ dblE, e.1 < N ∧ e.2 < N)
    (H : ℕ → ℕ+)
    (hHEq : ∀ e ∈ eqE, (H e.2).val = (H e.1).val)
    (hHInc : ∀ e ∈ incE, (H e.2).val = (H e.1).val + 1)
    (hHDbl : ∀ e ∈ dblE, (H e.2).val = 2 * (H e.1).val) :
    let edges := eqE ++ incE ++ dblE
    let comp := compRoots N edges
    let aff := affOffsets N eqE incE dblE comp
    let B := superBias N
    let powN := 2 ^ N
    (∀ r < N, comp.getD r N = r → aff.getD r none = some (N, B)) ∧
    (∀ v < N,
      let pv := ((aff.getD v none).getD (N, B)).1
      let sBv := ((aff.getD v none).getD (N, B)).2
      pv ≤ 2 * N ∧ B - N * 2 ^ (2 * N) ≤ sBv ∧ sBv ≤ B + N * 2 ^ (2 * N) ∧
      powN * (H v).val + B = 2 ^ pv * (H (comp.getD v N)).val + sBv) := by
  set edges := eqE ++ incE ++ dblE
  set B := superBias N
  set powN := 2 ^ N
  have hedgeLt : ∀ e ∈ edges, e.1 < N ∧ e.2 < N := by
    intro e he
    rcases List.mem_append.mp he with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact heqE e h1
      · exact hincE e h2
    · exact hdblE e h3
  set comp := compRoots N edges
  obtain ⟨hcompLt, hcompReach, hcompMin, hcompEq⟩ := compRoots_spec N edges hedgeLt
  set initA : List (Option (ℕ × ℕ)) :=
    (List.range N).map fun v => if comp.getD v N == v then some (N, B) else none
  let A (t : ℕ) : List (Option (ℕ × ℕ)) := (affStep N eqE incE dblE)^[t] initA
  have hBdiv : ∀ k ≤ 2 * N + 2, 2 ^ k ∣ B := fun k hk =>
    dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hk) _
  have hN2N : ∀ t ≤ N, t * 2 ^ (N + t) ≤ N * 2 ^ (2 * N) := fun t ht =>
    Nat.mul_le_mul ht (Nat.pow_le_pow_right (by omega) (by omega))
  have hBbig : 4 * (N * 2 ^ (2 * N)) < B := by
    dsimp only [B]; rw [superBias_eq]
    have hpow : 2 ^ (2 * N + 2) = 4 * 2 ^ (2 * N) := by rw [Nat.pow_add]; ring
    rw [hpow]
    have hpos : 0 < 2 ^ (2 * N) := by positivity
    nlinarith
  have hpowLeB : powN ≤ 2 ^ (2 * N) := Nat.pow_le_pow_right (by omega) (by omega)
  have hrootAff : ∀ r < N, comp.getD r N = r → ∀ t, (A t).getD r none = some (N, B) := by
    intro r hrLt hcr t; induction t with
    | zero =>
      rw [show A 0 = initA from rfl, List.getD_eq_getElem _ _ (by simp [initA, hrLt])]
      simp only [initA, List.getElem_map, List.getElem_range, hcr, beq_self_eq_true, ↓reduceIte]
    | succ t iht =>
      have hAt : A (t + 1) = affStep N eqE incE dblE (A t) := Function.iterate_succ_apply' ..
      rw [hAt, affStep_getD _ _ _ _ _ hrLt]
      dsimp only
      rw [iht, optOrElse_some]
  have hsound : ∀ t ≤ N, ∀ v < N, ∀ x : ℕ × ℕ, (A t).getD v none = some x →
      N - t ≤ x.1 ∧ x.1 ≤ N + t ∧ 2 ^ (N - t) ∣ x.2 ∧
      B - t * 2 ^ (N + t) ≤ x.2 ∧ x.2 ≤ B + t * 2 ^ (N + t) ∧
      powN * (H v).val + B = 2 ^ x.1 * (H (comp.getD v N)).val + x.2 := by
    intro t; induction t with
    | zero =>
      intro _ v hv x hx
      rw [show A 0 = initA from rfl, List.getD_eq_getElem _ _ (by simp [initA, hv])] at hx
      simp only [initA, List.getElem_map, List.getElem_range] at hx
      split_ifs at hx with hrv
      · injection hx with h; subst h
        have hceq : comp.getD v N = v := beq_iff_eq.mp hrv
        refine ⟨by omega, by omega, hBdiv N (by omega), by simp, by simp, ?_⟩
        rw [hceq]
    | succ t ih =>
      intro ht1 v hv x hx
      have htLt : t < N := by omega
      have hpowLeN2N : powN ≤ N * 2 ^ (2 * N) :=
        le_trans hpowLeB (Nat.le_mul_of_pos_left _ (by omega))
      have hAt : A (t + 1) = affStep N eqE incE dblE (A t) := Function.iterate_succ_apply' ..
      rw [hAt, affStep_getD _ _ _ _ _ hv] at hx
      dsimp only at hx
      have hweak : ∀ y : ℕ × ℕ,
          (N - t ≤ y.1 ∧ y.1 ≤ N + t ∧ 2 ^ (N - t) ∣ y.2 ∧
           B - t * 2 ^ (N + t) ≤ y.2 ∧ y.2 ≤ B + t * 2 ^ (N + t) ∧
           powN * (H v).val + B = 2 ^ y.1 * (H (comp.getD v N)).val + y.2) →
          (N - (t + 1) ≤ y.1 ∧ y.1 ≤ N + (t + 1) ∧ 2 ^ (N - (t + 1)) ∣ y.2 ∧
           B - (t + 1) * 2 ^ (N + (t + 1)) ≤ y.2 ∧ y.2 ≤ B + (t + 1) * 2 ^ (N + (t + 1)) ∧
           powN * (H v).val + B = 2 ^ y.1 * (H (comp.getD v N)).val + y.2) := by
        intro y ⟨h1, h2, h3, h4, h5, h6⟩
        have hstepB : t * 2 ^ (N + t) ≤ (t + 1) * 2 ^ (N + (t + 1)) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
        exact ⟨by omega, by omega, dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h3,
          by omega, by omega, h6⟩
      have hcompStep : ∀ u w, ((u, w) ∈ edges ∨ (w, u) ∈ edges) → u < N → w < N →
          comp.getD u N = comp.getD w N := fun u w he hu hw =>
        hcompEq u w 1 (.step (.refl u hu) hw he)
      have hfoldProp : ∀ (l : List (ℕ × ℕ)) (step : ℕ × ℕ → Option (ℕ × ℕ))
          (P : ℕ × ℕ → Prop),
          (∀ e ∈ l, ∀ y, step e = some y → P y) →
          ∀ y, l.foldl (fun acc e => optOrElse acc (step e)) none = some y → P y := by
        intro l step P hst
        have aux : ∀ (m : List (ℕ × ℕ)) (init : Option (ℕ × ℕ)),
            (∀ e ∈ m, ∀ y, step e = some y → P y) →
            (∀ y, init = some y → P y) →
            ∀ y, m.foldl (fun acc e => optOrElse acc (step e)) init = some y → P y := by
          intro m; induction m with
          | nil => intro init _ hi; exact hi
          | cons e rest ihM =>
            intro init hm hi
            apply ihM _ (fun e' he' => hm e' (List.mem_cons_of_mem _ he'))
            intro y hy; dsimp only at hy
            cases init with
            | some z => rw [optOrElse_some] at hy; exact hi y hy
            | none => rw [optOrElse_none] at hy; exact hm e List.mem_cons_self y hy
        exact aux l none hst (fun _ h => by cases h)
      let P (y : ℕ × ℕ) : Prop :=
        N - (t + 1) ≤ y.1 ∧ y.1 ≤ N + (t + 1) ∧ 2 ^ (N - (t + 1)) ∣ y.2 ∧
        B - (t + 1) * 2 ^ (N + (t + 1)) ≤ y.2 ∧ y.2 ≤ B + (t + 1) * 2 ^ (N + (t + 1)) ∧
        powN * (H v).val + B = 2 ^ y.1 * (H (comp.getD v N)).val + y.2
      have hBeq : superBias N = B := rfl
      have hPeq : 2 ^ N = powN := rfl
      cases hcur : (A t).getD v none with
      | some y =>
        rw [hcur, optOrElse_some] at hx; injection hx with h; subst h
        exact hweak y (ih (by omega) v hv y hcur)
      | none =>
        rw [hcur, optOrElse_none] at hx
        cases hfe : eqE.foldl _ none with
        | some y =>
          rw [hfe, optOrElse_some] at hx; injection hx with h; subst h
          refine hfoldProp eqE _ P (fun e he z hz => ?_) y hfe
          rw [hBeq] at hz
          have ⟨h1, h2⟩ := heqE e he
          have heMem : (e.1, e.2) ∈ edges := List.mem_append_left _ (List.mem_append_left _ he)
          split_ifs at hz with hv2 hv1
          · have hvEq : e.2 = v := beq_iff_eq.mp hv2
            cases hu : (A t).getD e.1 none with
            | none => rw [hu, optMapPair_none] at hz; cases hz
            | some u =>
              rw [hu, optMapPair_some] at hz; injection hz with h; subst h
              obtain ⟨hp1, hp2, hdvd, hb1, hb2, heqn⟩ := ih (by omega) e.1 h1 u hu
              have hleT := hN2N t (by omega)
              have hclP : min (2 * N) u.1 = u.1 := Nat.min_eq_right (by omega)
              have hclB : natBinMin (2 * B) u.2 = u.2 := by
                rw [natBinMin_eq_min]; exact Nat.min_eq_right (by omega)
              rw [hclP, hclB]
              have hce := hcompStep e.1 v (.inl (hvEq ▸ heMem)) h1 hv
              have hHeq := hHEq e he; rw [hvEq] at hHeq
              exact hweak u ⟨hp1, hp2, hdvd, hb1, hb2, by rw [hHeq, ← hce]; exact heqn⟩
          · have hvEq : e.1 = v := beq_iff_eq.mp hv1
            cases hu : (A t).getD e.2 none with
            | none => rw [hu, optMapPair_none] at hz; cases hz
            | some u =>
              rw [hu, optMapPair_some] at hz; injection hz with h; subst h
              obtain ⟨hp1, hp2, hdvd, hb1, hb2, heqn⟩ := ih (by omega) e.2 h2 u hu
              have hleT := hN2N t (by omega)
              have hclP : min (2 * N) u.1 = u.1 := Nat.min_eq_right (by omega)
              have hclB : natBinMin (2 * B) u.2 = u.2 := by
                rw [natBinMin_eq_min]; exact Nat.min_eq_right (by omega)
              rw [hclP, hclB]
              have hce := hcompStep e.2 v (.inr (hvEq ▸ heMem)) h2 hv
              have hHeq := hHEq e he; rw [hvEq] at hHeq
              exact hweak u ⟨hp1, hp2, hdvd, hb1, hb2, by rw [← hHeq, ← hce]; exact heqn⟩
        | none =>
          rw [hfe, optOrElse_none] at hx
          cases hfi : incE.foldl _ none with
          | some y =>
            rw [hfi, optOrElse_some] at hx; injection hx with h; subst h
            refine hfoldProp incE _ P (fun e he z hz => ?_) y hfi
            rw [hBeq, hPeq] at hz
            have ⟨h1, h2⟩ := hincE e he
            have heMem : (e.1, e.2) ∈ edges := List.mem_append_left _ (List.mem_append_right _ he)
            split_ifs at hz with hv2 hv1
            · have hvEq : e.2 = v := beq_iff_eq.mp hv2
              cases hu : (A t).getD e.1 none with
              | none => rw [hu, optMapPair_none] at hz; cases hz
              | some u =>
                rw [hu, optMapPair_some] at hz; injection hz with h; subst h
                obtain ⟨hp1, hp2, hdvd, hb1, hb2, heqn⟩ := ih (by omega) e.1 h1 u hu
                have hleT := hN2N t (by omega)
                have hclP : min (2 * N) u.1 = u.1 := Nat.min_eq_right (by omega)
                have hclB : natBinMin (2 * B) (u.2 + powN) = u.2 + powN := by
                  rw [natBinMin_eq_min]; exact Nat.min_eq_right (by omega)
                rw [hclP, hclB]; dsimp only [P]
                have hce := hcompStep e.1 v (.inl (hvEq ▸ heMem)) h1 hv
                have hHi := hHInc e he; rw [hvEq] at hHi
                have hpowStep : t * 2 ^ (N + t) + powN ≤ (t + 1) * 2 ^ (N + (t + 1)) := by
                  have hle1 : t * 2 ^ (N + t) ≤ t * 2 ^ (N + (t + 1)) :=
                    Nat.mul_le_mul_left t (Nat.pow_le_pow_right (by omega) (by omega))
                  have hle2 : powN ≤ 2 ^ (N + (t + 1)) :=
                    Nat.pow_le_pow_right (by omega) (by omega)
                  calc t * 2 ^ (N + t) + powN ≤ t * 2 ^ (N + (t + 1)) + 2 ^ (N + (t + 1)) :=
                      Nat.add_le_add hle1 hle2
                    _ = (t + 1) * 2 ^ (N + (t + 1)) := by ring
                have hbLow : B - (t + 1) * 2 ^ (N + (t + 1)) ≤ u.2 + powN :=
                  le_trans (Nat.sub_le_sub_left (le_trans (Nat.le_add_right _ powN) hpowStep) B)
                    (le_trans hb1 (Nat.le_add_right u.2 powN))
                have hbHi : u.2 + powN ≤ B + (t + 1) * 2 ^ (N + (t + 1)) := by
                  calc u.2 + powN ≤ (B + t * 2 ^ (N + t)) + powN := Nat.add_le_add_right hb2 powN
                    _ = B + (t * 2 ^ (N + t) + powN) := by rw [Nat.add_assoc]
                    _ ≤ B + (t + 1) * 2 ^ (N + (t + 1)) := Nat.add_le_add_left hpowStep B
                refine ⟨by omega, by omega,
                  dvd_add (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdvd)
                    (Nat.pow_dvd_pow 2 (by omega)), hbLow, hbHi, ?_⟩
                rw [hHi, ← hce, Nat.mul_add, mul_one]; omega
            · have hvEq : e.1 = v := beq_iff_eq.mp hv1
              cases hu : (A t).getD e.2 none with
              | none => rw [hu, optMapPair_none] at hz; cases hz
              | some u =>
                rw [hu, optMapPair_some] at hz; injection hz with h; subst h
                obtain ⟨hp1, hp2, hdvd, hb1, hb2, heqn⟩ := ih (by omega) e.2 h2 u hu
                have hleT := hN2N t (by omega)
                have hclP : min (2 * N) u.1 = u.1 := Nat.min_eq_right (by omega)
                have hclB : natBinMin (2 * B) (u.2 - powN) = u.2 - powN := by
                  rw [natBinMin_eq_min]
                  exact Nat.min_eq_right (le_trans (Nat.sub_le _ _) (by omega))
                rw [hclP, hclB]; dsimp only [P]
                have hce := hcompStep e.2 v (.inr (hvEq ▸ heMem)) h2 hv
                have hHi := hHInc e he; rw [hvEq] at hHi
                have hpowStep : t * 2 ^ (N + t) + powN ≤ (t + 1) * 2 ^ (N + (t + 1)) := by
                  have hle1 : t * 2 ^ (N + t) ≤ t * 2 ^ (N + (t + 1)) :=
                    Nat.mul_le_mul_left t (Nat.pow_le_pow_right (by omega) (by omega))
                  have hle2 : powN ≤ 2 ^ (N + (t + 1)) :=
                    Nat.pow_le_pow_right (by omega) (by omega)
                  calc t * 2 ^ (N + t) + powN ≤ t * 2 ^ (N + (t + 1)) + 2 ^ (N + (t + 1)) :=
                      Nat.add_le_add hle1 hle2
                    _ = (t + 1) * 2 ^ (N + (t + 1)) := by ring
                have hsubLe : powN ≤ u.2 := by omega
                have hbLow : B - (t + 1) * 2 ^ (N + (t + 1)) ≤ u.2 - powN := by
                  calc B - (t + 1) * 2 ^ (N + (t + 1))
                      ≤ B - (t * 2 ^ (N + t) + powN) := Nat.sub_le_sub_left hpowStep B
                    _ = (B - t * 2 ^ (N + t)) - powN := Nat.sub_add_eq B _ powN
                    _ ≤ u.2 - powN := Nat.sub_le_sub_right hb1 powN
                have hbHi : u.2 - powN ≤ B + (t + 1) * 2 ^ (N + (t + 1)) :=
                  le_trans (Nat.sub_le u.2 powN)
                    (le_trans hb2
                      (Nat.add_le_add_left (le_trans (Nat.le_add_right _ powN) hpowStep) B))
                refine ⟨by omega, by omega,
                  Nat.dvd_sub (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdvd)
                    (Nat.pow_dvd_pow 2 (by omega)), hbLow, hbHi, ?_⟩
                rw [hHi, Nat.mul_add, mul_one] at heqn; rw [← hce]; omega
          | none =>
            rw [hfi, optOrElse_none] at hx
            refine hfoldProp dblE _ P (fun e he z hz => ?_) x hx
            rw [hBeq] at hz
            have ⟨h1, h2⟩ := hdblE e he
            have heMem : (e.1, e.2) ∈ edges := List.mem_append_right _ he
            split_ifs at hz with hv2 hv1
            · have hvEq : e.2 = v := beq_iff_eq.mp hv2
              cases hu : (A t).getD e.1 none with
              | none => rw [hu, optMapPair_none] at hz; cases hz
              | some u =>
                rw [hu, optMapPair_some] at hz; injection hz with h; subst h
                obtain ⟨hp1, hp2, hdvd, hb1, hb2, heqn⟩ := ih (by omega) e.1 h1 u hu
                have hleT := hN2N t (by omega)
                have hclP : min (2 * N) (u.1 + 1) = u.1 + 1 := Nat.min_eq_right (by omega)
                have hclB : natBinMin (2 * B) (2 * u.2 - B) = 2 * u.2 - B := by
                  rw [natBinMin_eq_min]; exact Nat.min_eq_right (by omega)
                rw [hclP, hclB]
                have hce := hcompStep e.1 v (.inl (hvEq ▸ heMem)) h1 hv
                have hHd := hHDbl e he; rw [hvEq] at hHd
                have hpowStep : 2 * (t * 2 ^ (N + t)) ≤ (t + 1) * 2 ^ (N + (t + 1)) := by
                  have h2n : 2 ^ (N + (t + 1)) = 2 * 2 ^ (N + t) := by
                    rw [show N + (t + 1) = (N + t) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
                  rw [h2n]
                  calc 2 * (t * 2 ^ (N + t)) = t * (2 * 2 ^ (N + t)) := by ring
                    _ ≤ (t + 1) * (2 * 2 ^ (N + t)) := Nat.mul_le_mul_right _ (by omega)
                refine ⟨by omega, by omega,
                  Nat.dvd_sub
                    (dvd_mul_of_dvd_right (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdvd) 2)
                    (hBdiv (N - (t + 1)) (by omega)), by omega, by omega, ?_⟩
                rw [hHd, ← hce]
                have h2p : 2 ^ (u.1 + 1) = 2 * 2 ^ u.1 := by rw [Nat.pow_succ, Nat.mul_comm]
                dsimp only; rw [h2p, mul_left_comm powN 2, mul_assoc]; omega
            · have hvEq : e.1 = v := beq_iff_eq.mp hv1
              cases hu : (A t).getD e.2 none with
              | none => rw [hu, optMapPair_none] at hz; cases hz
              | some u =>
                rw [hu, optMapPair_some] at hz; injection hz with h; subst h
                obtain ⟨hp1, hp2, hdvd, hb1, hb2, heqn⟩ := ih (by omega) e.2 h2 u hu
                have hleT := hN2N t (by omega)
                have hclP : min (2 * N) (u.1 - 1) = u.1 - 1 := Nat.min_eq_right (by omega)
                have hclB : natBinMin (2 * B) ((u.2 + B) / 2) = (u.2 + B) / 2 := by
                  rw [natBinMin_eq_min]; exact Nat.min_eq_right (by omega)
                rw [hclP, hclB]
                have hce := hcompStep e.2 v (.inr (hvEq ▸ heMem)) h2 hv
                have hHd := hHDbl e he; rw [hvEq] at hHd
                have hpowSplit : 2 ^ (N - t) = 2 * 2 ^ (N - (t + 1)) := by
                  rw [show N - t = (N - (t + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
                have h2dvdSum : 2 * 2 ^ (N - (t + 1)) ∣ u.2 + B :=
                  dvd_add (hpowSplit ▸ hdvd) (hpowSplit ▸ hBdiv (N - t) (by omega))
                obtain ⟨qsum, hqsum⟩ := h2dvdSum
                have hdivEq : (u.2 + B) / 2 = 2 ^ (N - (t + 1)) * qsum := by
                  rw [hqsum, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
                have h2mulDiv : 2 * ((u.2 + B) / 2) = u.2 + B := by
                  rw [hdivEq, ← mul_assoc, hqsum]
                have hstepB : t * 2 ^ (N + t) ≤ (t + 1) * 2 ^ (N + (t + 1)) :=
                  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
                have h2p : 2 ^ u.1 = 2 * 2 ^ (u.1 - 1) := by
                  conv_lhs => rw [show u.1 = (u.1 - 1) + 1 by omega]
                  rw [Nat.pow_succ, Nat.mul_comm]
                refine ⟨by omega, by omega, ⟨qsum, hdivEq⟩, by omega, by omega, ?_⟩
                rw [hHd, mul_left_comm powN 2, h2p, mul_assoc] at heqn; rw [← hce]; dsimp only
                omega
  have hfoldSome : ∀ (l : List (ℕ × ℕ)) (step : ℕ × ℕ → Option (ℕ × ℕ))
      (e0 : ℕ × ℕ), e0 ∈ l → (step e0).isSome = true →
      (l.foldl (fun acc e => optOrElse acc (step e)) none).isSome = true := by
    intro l step e0 he0 hs
    have aux : ∀ (m : List (ℕ × ℕ)) (init : Option (ℕ × ℕ)),
        (init.isSome = true ∨ ∃ e ∈ m, (step e).isSome = true) →
        (m.foldl (fun acc e => optOrElse acc (step e)) init).isSome = true := by
      intro m; induction m with
      | nil =>
        intro init h; rcases h with hi | ⟨e, he, _⟩
        · exact hi
        · cases he
      | cons e rest ihM =>
        intro init h; apply ihM
        rcases h with hi | ⟨e', he', hs'⟩
        · left; cases init with
          | none => simp at hi
          | some _ => rfl
        · rcases List.mem_cons.mp he' with rfl | hrest
          · left; dsimp only; cases init with
            | some _ => rfl
            | none => rw [optOrElse_none]; exact hs'
          · right; exact ⟨e', hrest, hs'⟩
    exact aux l none (.inr ⟨e0, he0, hs⟩)
  have horSome : ∀ (a b : Option (ℕ × ℕ)), (a.isSome = true ∨ b.isSome = true) →
      (optOrElse a b).isSome = true := by
    intro a b h; cases a with
    | some _ => rfl
    | none => rw [optOrElse_none]; exact h.resolve_left (by simp)
  have hmapSome : ∀ f (o : Option (ℕ × ℕ)), o.isSome = true →
      (optMapPair f o).isSome = true := fun f o ho => by
    cases o with
    | none => simp at ho
    | some _ => rfl
  have hreachSome : ∀ k u v, UndirReach N edges k u v →
      ((A 0).getD u none).isSome = true →
      ∀ t, k ≤ t → ((A t).getD v none).isSome = true := by
    intro k u v hr; induction hr with
    | refl x hx =>
      intro h0 t _
      induction t with
      | zero => exact h0
      | succ t iht =>
        have hAt : A (t + 1) = affStep N eqE incE dblE (A t) := Function.iterate_succ_apply' ..
        rw [hAt, affStep_getD _ _ _ _ _ hx]
        dsimp only
        exact horSome _ _ (.inl (iht (Nat.zero_le _)))
    | @step k' u' v' w' hprev hw' he ih =>
      intro h0 t ht
      cases t with
      | zero => omega
      | succ t =>
        have hprevS := ih h0 t (by omega)
        have hAt : A (t + 1) = affStep N eqE incE dblE (A t) := Function.iterate_succ_apply' ..
        rw [hAt, affStep_getD _ _ _ _ _ hw']
        dsimp only
        rcases he with hfwd | hbwd
        · rcases List.mem_append.mp hfwd with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · refine horSome _ _ (.inr (horSome _ _ (.inl (hfoldSome eqE _ (v', w') h1 ?_))))
              simp only [beq_self_eq_true, ↓reduceIte]; exact hmapSome _ _ hprevS
            · refine horSome _ _ (.inr (horSome _ _ (.inr (horSome _ _
                (.inl (hfoldSome incE _ (v', w') h2 ?_))))))
              simp only [beq_self_eq_true, ↓reduceIte]; exact hmapSome _ _ hprevS
          · refine horSome _ _ (.inr (horSome _ _ (.inr (horSome _ _
              (.inr (hfoldSome dblE _ (v', w') h3 ?_))))))
            simp only [beq_self_eq_true, ↓reduceIte]; exact hmapSome _ _ hprevS
        · rcases List.mem_append.mp hbwd with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · refine horSome _ _ (.inr (horSome _ _ (.inl (hfoldSome eqE _ (w', v') h1 ?_))))
              by_cases hEq : v' = w'
              · subst hEq; simp only [beq_self_eq_true, ↓reduceIte]; exact hmapSome _ _ hprevS
              · simp only [beq_eq_false_iff_ne.mpr hEq, Bool.false_eq_true, ↓reduceIte,
                  beq_self_eq_true]
                exact hmapSome _ _ hprevS
            · refine horSome _ _ (.inr (horSome _ _ (.inr (horSome _ _
                (.inl (hfoldSome incE _ (w', v') h2 ?_))))))
              by_cases hEq : v' = w'
              · subst hEq; simp only [beq_self_eq_true, ↓reduceIte]; exact hmapSome _ _ hprevS
              · simp only [beq_eq_false_iff_ne.mpr hEq, Bool.false_eq_true, ↓reduceIte,
                  beq_self_eq_true]
                exact hmapSome _ _ hprevS
          · refine horSome _ _ (.inr (horSome _ _ (.inr (horSome _ _
              (.inr (hfoldSome dblE _ (w', v') h3 ?_))))))
            by_cases hEq : v' = w'
            · subst hEq; simp only [beq_self_eq_true, ↓reduceIte]; exact hmapSome _ _ hprevS
            · simp only [beq_eq_false_iff_ne.mpr hEq, Bool.false_eq_true, ↓reduceIte,
                beq_self_eq_true]
              exact hmapSome _ _ hprevS
  refine ⟨fun r hr hcr => hrootAff r hr hcr N, fun v hv => ?_⟩
  set r := comp.getD v N
  have hrLt : r < N := hcompLt v hv
  obtain ⟨k, hr⟩ := hcompReach v hv
  obtain ⟨k', hk', hr'⟩ := undirReach_simple hr
  have hcr : comp.getD r N = r := le_antisymm (hcompMin r r 0 (.refl r hrLt))
    (by
      obtain ⟨kr, hrr⟩ := hcompReach r hrLt
      exact hcompMin (comp.getD r N) v _ (undirReach_trans hrr hr))
  have hinitR : ((A 0).getD r none).isSome = true := by
    rw [hrootAff r hrLt hcr 0]; rfl
  have hsomeV := hreachSome k' r v hr' hinitR N (by omega)
  cases hgv : (A N).getD v none with
  | none => rw [hgv] at hsomeV; cases hsomeV
  | some x =>
    rw [affOffsets_eq_iterate]
    change ((((A N).getD v none).getD (N, B)).1 ≤ 2 * N ∧
      B - N * 2 ^ (2 * N) ≤ (((A N).getD v none).getD (N, B)).2 ∧
      (((A N).getD v none).getD (N, B)).2 ≤ B + N * 2 ^ (2 * N) ∧
      powN * (H v).val + B = 2 ^ (((A N).getD v none).getD (N, B)).1 * (H r).val +
        (((A N).getD v none).getD (N, B)).2)
    rw [hgv, Option.getD_some]
    obtain ⟨_, hp2, _, hb1, hb2, heqn⟩ := hsound N le_rfl v hv x hgv
    have h2N : N + N = 2 * N := by omega
    rw [h2N] at hb1 hb2
    exact ⟨by omega, hb1, hb2, heqn⟩

private abbrev affGetP (N : ℕ) (aff : List (Option (ℕ × ℕ))) (v : ℕ) : ℕ :=
  ((aff.getD v none).getD (N, superBias N)).1

private abbrev affGetB (N : ℕ) (aff : List (Option (ℕ × ℕ))) (v : ℕ) : ℕ :=
  ((aff.getD v none).getD (N, superBias N)).2

private theorem rootValBin_of_spec (N : ℕ) (origs : List ℕ) (eqE incE dblE : List (ℕ × ℕ))
    (comp : List ℕ) (aff : List (Option (ℕ × ℕ)))
    (horig : ∀ u ∈ origs, u < N)
    (heqE : ∀ e ∈ eqE, e.1 < N ∧ e.2 < N)
    (hincE : ∀ e ∈ incE, e.1 < N ∧ e.2 < N)
    (hdblE : ∀ e ∈ dblE, e.1 < N ∧ e.2 < N)
    (H : ℕ → ℕ+)
    (hHO : ∀ u ∈ origs, (H u).val = 1)
    (hHEq : ∀ e ∈ eqE, (H e.2).val = (H e.1).val)
    (hHInc : ∀ e ∈ incE, (H e.2).val = (H e.1).val + 1)
    (hHDbl : ∀ e ∈ dblE, (H e.2).val = 2 * (H e.1).val)
    (hcompEq : ∀ u v k, UndirReach N (eqE ++ incE ++ dblE) k u v → comp.getD u N = comp.getD v N)
    (hrootAff : ∀ r < N, comp.getD r N = r → aff.getD r none = some (N, superBias N))
    (haffSpec : ∀ v < N,
      affGetP N aff v ≤ 2 * N ∧
      superBias N - N * 2 ^ (2 * N) ≤ affGetB N aff v ∧
      affGetB N aff v ≤ superBias N + N * 2 ^ (2 * N) ∧
      2 ^ N * (H v).val + superBias N =
        2 ^ affGetP N aff v * (H (comp.getD v N)).val + affGetB N aff v)
    (r : ℕ) (hrLt : r < N) (hcr : comp.getD r N = r) :
    let B := superBias N
    let powN := 2 ^ N
    let Xr := rootValBin N origs eqE incE dblE comp aff r
    Xr ≤ 4 * B + powN ∧
    (∀ v < N, comp.getD v N = r →
      powN ≤ 2 ^ affGetP N aff v * Xr + affGetB N aff v - B ∧
      powN ∣ 2 ^ affGetP N aff v * Xr + affGetB N aff v - B ∧
      B ≤ 2 ^ affGetP N aff v * Xr + affGetB N aff v) ∧
    ((∃ u ∈ origs, comp.getD u N = r) → Xr = (H r).val) ∧
    (∀ e ∈ eqE, comp.getD e.1 N = r →
      2 ^ affGetP N aff e.2 * Xr + affGetB N aff e.2 =
        2 ^ affGetP N aff e.1 * Xr + affGetB N aff e.1) ∧
    (∀ e ∈ incE, comp.getD e.1 N = r →
      2 ^ affGetP N aff e.2 * Xr + affGetB N aff e.2 =
        2 ^ affGetP N aff e.1 * Xr + affGetB N aff e.1 + powN) ∧
    (∀ e ∈ dblE, comp.getD e.1 N = r →
      2 ^ affGetP N aff e.2 * Xr + affGetB N aff e.2 + B =
        2 ^ (affGetP N aff e.1 + 1) * Xr + 2 * affGetB N aff e.1) := by
  set B := superBias N
  set powN := 2 ^ N
  have hBdiv : ∀ k ≤ 2 * N + 2, 2 ^ k ∣ B := fun k hk =>
    dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hk) _
  have hBbig : 4 * (N * 2 ^ (2 * N)) < B := by
    dsimp only [B]; rw [superBias_eq]
    have hpow : 2 ^ (2 * N + 2) = 4 * 2 ^ (2 * N) := by rw [Nat.pow_add]; ring
    rw [hpow]
    have : 0 < 2 ^ (2 * N) := by positivity
    nlinarith
  have hpowLeB : powN ≤ 2 ^ (2 * N) := Nat.pow_le_pow_right (by omega) (by omega)
  have hgetP : ∀ v < N, affGetP N aff v ≤ 2 * N ∧ B - N * 2 ^ (2 * N) ≤ affGetB N aff v ∧
      affGetB N aff v ≤ B + N * 2 ^ (2 * N) ∧
      powN * (H v).val + B = 2 ^ affGetP N aff v * (H (comp.getD v N)).val + affGetB N aff v :=
    fun v hv => haffSpec v hv
  have hOfEqH : ∀ Xr, Xr = (H r).val → Xr ≤ 4 * B + powN →
      Xr ≤ 4 * B + powN ∧
      (∀ v < N, comp.getD v N = r →
        powN ≤ 2 ^ affGetP N aff v * Xr + affGetB N aff v - B ∧
        powN ∣ 2 ^ affGetP N aff v * Xr + affGetB N aff v - B ∧
        B ≤ 2 ^ affGetP N aff v * Xr + affGetB N aff v) ∧
      ((∃ u ∈ origs, comp.getD u N = r) → Xr = (H r).val) ∧
      (∀ e ∈ eqE, comp.getD e.1 N = r →
        2 ^ affGetP N aff e.2 * Xr + affGetB N aff e.2 =
          2 ^ affGetP N aff e.1 * Xr + affGetB N aff e.1) ∧
      (∀ e ∈ incE, comp.getD e.1 N = r →
        2 ^ affGetP N aff e.2 * Xr + affGetB N aff e.2 =
          2 ^ affGetP N aff e.1 * Xr + affGetB N aff e.1 + powN) ∧
      (∀ e ∈ dblE, comp.getD e.1 N = r →
        2 ^ affGetP N aff e.2 * Xr + affGetB N aff e.2 + B =
          2 ^ (affGetP N aff e.1 + 1) * Xr + 2 * affGetB N aff e.1) := by
    intro Xr hEq hBd; subst hEq
    refine ⟨hBd, fun v hv hcv => ?_, fun _ => rfl, fun e he hce => ?_, fun e he hce => ?_,
      fun e he hce => ?_⟩
    · obtain ⟨_, _, _, heqn⟩ := hgetP v hv
      rw [hcv] at heqn
      have hpos : 1 ≤ (H v).val := (H v).pos
      have hsub : 2 ^ affGetP N aff v * (H r).val + affGetB N aff v - B = powN * (H v).val := by
        omega
      rw [hsub]
      exact ⟨Nat.le_mul_of_pos_right _ hpos, dvd_mul_right _ _, by omega⟩
    · have ⟨h1, h2⟩ := heqE e he
      have hce2 : comp.getD e.2 N = r :=
        (hcompEq e.1 e.2 1 (.step (.refl e.1 h1) h2
          (.inl (List.mem_append_left _ (List.mem_append_left _ he))))).symm.trans hce
      obtain ⟨_, _, _, heq1⟩ := hgetP e.1 h1
      obtain ⟨_, _, _, heq2⟩ := hgetP e.2 h2
      rw [hce] at heq1; rw [hce2] at heq2
      rw [hHEq e he] at heq2; omega
    · have ⟨h1, h2⟩ := hincE e he
      have hce2 : comp.getD e.2 N = r :=
        (hcompEq e.1 e.2 1 (.step (.refl e.1 h1) h2
          (.inl (List.mem_append_left _ (List.mem_append_right _ he))))).symm.trans hce
      obtain ⟨_, _, _, heq1⟩ := hgetP e.1 h1
      obtain ⟨_, _, _, heq2⟩ := hgetP e.2 h2
      rw [hce] at heq1; rw [hce2] at heq2
      rw [hHInc e he, Nat.mul_add, mul_one] at heq2; omega
    · have ⟨h1, h2⟩ := hdblE e he
      have hce2 : comp.getD e.2 N = r :=
        (hcompEq e.1 e.2 1 (.step (.refl e.1 h1) h2
          (.inl (List.mem_append_right _ he)))).symm.trans hce
      obtain ⟨_, _, _, heq1⟩ := hgetP e.1 h1
      obtain ⟨_, _, _, heq2⟩ := hgetP e.2 h2
      rw [hce] at heq1; rw [hce2] at heq2
      have h2p : 2 ^ (affGetP N aff e.1 + 1) = 2 * 2 ^ affGetP N aff e.1 := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hHDbl e he, mul_left_comm powN 2] at heq2; rw [h2p, mul_assoc]; omega
  dsimp only
  generalize hXrEq : rootValBin N origs eqE incE dblE comp aff r = Xr
  rw [rootValBin_eq_ite] at hXrEq
  dsimp only at hXrEq
  split_ifs at hXrEq with h1 h2 h3 h4
  · obtain ⟨u0, ho1⟩ := Option.isSome_iff_exists.mp h1
    rw [ho1, Option.getD_some] at hXrEq
    subst hXrEq
    have huMem := List.mem_of_find?_eq_some ho1
    have hcu : comp.getD u0 N = r :=
      beq_iff_eq.mp (List.find?_some (p := fun u : ℕ => comp.getD u N == r) ho1)
    obtain ⟨_, hb1, hb2, heqn⟩ := hgetP u0 (horig u0 huMem)
    rw [hcu, hHO u0 huMem, mul_one] at heqn
    have hval : (powN + B - affGetB N aff u0) / 2 ^ affGetP N aff u0 = (H r).val := by
      have hsub : powN + B - affGetB N aff u0 = 2 ^ affGetP N aff u0 * (H r).val := by omega
      rw [hsub, Nat.mul_div_cancel_left _ (by positivity)]
    exact hOfEqH _ hval (by
      change (powN + B - affGetB N aff u0) / 2 ^ affGetP N aff u0 ≤ 4 * B + powN
      have := Nat.div_le_self (powN + B - affGetB N aff u0) (2 ^ affGetP N aff u0)
      omega)
  · obtain ⟨e, ho2⟩ := Option.isSome_iff_exists.mp h2
    rw [ho2, Option.getD_some] at hXrEq
    subst hXrEq
    have heMem := List.mem_of_find?_eq_some ho2
    have hp := List.find?_some
      (p := fun e : ℕ × ℕ =>
        comp.getD e.1 N == r && !(affGetP N aff e.1 == affGetP N aff e.2)) ho2
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hp
    have ⟨h1e, h2e⟩ := heqE e heMem
    have hce2 : comp.getD e.2 N = r :=
      (hcompEq e.1 e.2 1 (.step (.refl e.1 h1e) h2e
        (.inl (List.mem_append_left _ (List.mem_append_left _ heMem))))).symm.trans hp.1
    obtain ⟨_, hb1a, hb1b, heq1⟩ := hgetP e.1 h1e
    obtain ⟨_, hb2a, hb2b, heq2⟩ := hgetP e.2 h2e
    rw [hp.1] at heq1; rw [hce2] at heq2
    have hpowNe : 2 ^ affGetP N aff e.1 ≠ 2 ^ affGetP N aff e.2 := fun heq =>
      hp.2 ((Nat.pow_right_injective (by omega : 2 ≤ 2)) heq)
    have hval := natAbsDiff_div_eq (x := (H r).val) (B₁ := affGetB N aff e.1)
      (B₂ := affGetB N aff e.2) hpowNe (by rw [hHEq e heMem] at heq2; omega)
    exact hOfEqH _ hval (by
      change natAbsDiff (affGetB N aff e.2) (affGetB N aff e.1) /
        natAbsDiff (2 ^ affGetP N aff e.1) (2 ^ affGetP N aff e.2) ≤ 4 * B + powN
      have hdiv := Nat.div_le_self (natAbsDiff (affGetB N aff e.2) (affGetB N aff e.1))
        (natAbsDiff (2 ^ affGetP N aff e.1) (2 ^ affGetP N aff e.2))
      have habs : natAbsDiff (affGetB N aff e.2) (affGetB N aff e.1) ≤ 2 * B :=
        natAbsDiff_le (by omega) (by omega)
      exact le_trans hdiv (le_trans habs (Nat.le_trans (by omega) (Nat.le_add_right (4 * B) powN))))
  · obtain ⟨e, ho3⟩ := Option.isSome_iff_exists.mp h3
    rw [ho3, Option.getD_some] at hXrEq
    subst hXrEq
    have heMem := List.mem_of_find?_eq_some ho3
    have hp := List.find?_some
      (p := fun e : ℕ × ℕ =>
        comp.getD e.1 N == r && !(affGetP N aff e.1 == affGetP N aff e.2)) ho3
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hp
    have ⟨h1e, h2e⟩ := hincE e heMem
    have hce2 : comp.getD e.2 N = r :=
      (hcompEq e.1 e.2 1 (.step (.refl e.1 h1e) h2e
        (.inl (List.mem_append_left _ (List.mem_append_right _ heMem))))).symm.trans hp.1
    obtain ⟨_, hb1a, hb1b, heq1⟩ := hgetP e.1 h1e
    obtain ⟨_, hb2a, hb2b, heq2⟩ := hgetP e.2 h2e
    rw [hp.1] at heq1; rw [hce2] at heq2
    have hpowNe : 2 ^ affGetP N aff e.2 ≠ 2 ^ affGetP N aff e.1 := fun heq =>
      hp.2 ((Nat.pow_right_injective (by omega : 2 ≤ 2)) heq).symm
    have hval := natAbsDiff_div_eq (x := (H r).val) (B₁ := affGetB N aff e.2)
      (B₂ := affGetB N aff e.1 + powN) hpowNe
      (by rw [hHInc e heMem, Nat.mul_add, mul_one] at heq2; omega)
    exact hOfEqH _ hval (by
      change natAbsDiff (affGetB N aff e.1 + powN) (affGetB N aff e.2) /
        natAbsDiff (2 ^ affGetP N aff e.2) (2 ^ affGetP N aff e.1) ≤ 4 * B + powN
      have hdiv := Nat.div_le_self (natAbsDiff (affGetB N aff e.1 + powN) (affGetB N aff e.2))
        (natAbsDiff (2 ^ affGetP N aff e.2) (2 ^ affGetP N aff e.1))
      have hb1Le : affGetB N aff e.1 ≤ 2 * B := by omega
      have hb2Le : affGetB N aff e.2 ≤ 2 * B := by omega
      have habs : natAbsDiff (affGetB N aff e.1 + powN) (affGetB N aff e.2) ≤ 2 * B + powN :=
        natAbsDiff_le (Nat.add_le_add_right hb1Le powN) (le_trans hb2Le (Nat.le_add_right _ _))
      exact le_trans hdiv (le_trans habs (Nat.add_le_add_right (by omega) powN)))
  · obtain ⟨e, ho4⟩ := Option.isSome_iff_exists.mp h4
    rw [ho4, Option.getD_some] at hXrEq
    subst hXrEq
    have heMem := List.mem_of_find?_eq_some ho4
    have hp := List.find?_some
      (p := fun e : ℕ × ℕ =>
        comp.getD e.1 N == r && !(affGetP N aff e.1 + 1 == affGetP N aff e.2)) ho4
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hp
    have ⟨h1e, h2e⟩ := hdblE e heMem
    have hce2 : comp.getD e.2 N = r :=
      (hcompEq e.1 e.2 1 (.step (.refl e.1 h1e) h2e
        (.inl (List.mem_append_right _ heMem)))).symm.trans hp.1
    obtain ⟨_, hb1a, hb1b, heq1⟩ := hgetP e.1 h1e
    obtain ⟨_, hb2a, hb2b, heq2⟩ := hgetP e.2 h2e
    rw [hp.1] at heq1; rw [hce2] at heq2
    have hpowNe : 2 ^ affGetP N aff e.2 ≠ 2 ^ (affGetP N aff e.1 + 1) := fun heq =>
      hp.2 ((Nat.pow_right_injective (by omega : 2 ≤ 2)) heq).symm
    have h2p : 2 ^ (affGetP N aff e.1 + 1) = 2 * 2 ^ affGetP N aff e.1 := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hval := natAbsDiff_div_eq (x := (H r).val) (B₁ := affGetB N aff e.2 + B)
      (B₂ := 2 * affGetB N aff e.1) hpowNe
      (by rw [hHDbl e heMem, mul_left_comm powN 2] at heq2; rw [h2p, mul_assoc]; omega)
    exact hOfEqH _ hval (by
      change natAbsDiff (2 * affGetB N aff e.1) (affGetB N aff e.2 + B) /
        natAbsDiff (2 ^ affGetP N aff e.2) (2 ^ (affGetP N aff e.1 + 1)) ≤ 4 * B + powN
      have hdiv := Nat.div_le_self (natAbsDiff (2 * affGetB N aff e.1) (affGetB N aff e.2 + B))
        (natAbsDiff (2 ^ affGetP N aff e.2) (2 ^ (affGetP N aff e.1 + 1)))
      have habs : natAbsDiff (2 * affGetB N aff e.1) (affGetB N aff e.2 + B) ≤ 4 * B :=
        natAbsDiff_le (by omega) (by omega)
      exact le_trans hdiv (le_trans habs (Nat.le_add_right (4 * B) powN)))
  · subst hXrEq
    have ho1 : (origs.find? fun u => comp.getD u N == r) = none :=
      Option.not_isSome_iff_eq_none.mp h1
    have ho2 : (eqE.find? fun e =>
        comp.getD e.1 N == r && !(affGetP N aff e.1 == affGetP N aff e.2)) = none :=
      Option.not_isSome_iff_eq_none.mp h2
    have ho3 : (incE.find? fun e =>
        comp.getD e.1 N == r && !(affGetP N aff e.1 == affGetP N aff e.2)) = none :=
      Option.not_isSome_iff_eq_none.mp h3
    have ho4 : (dblE.find? fun e =>
        comp.getD e.1 N == r && !(affGetP N aff e.1 + 1 == affGetP N aff e.2)) = none :=
      Option.not_isSome_iff_eq_none.mp h4
    set minPair := (List.range N).foldl (fun acc w =>
      if comp.getD w N == r then
        let pw := affGetP N aff w
        if pw < acc.1 then (pw, affGetB N aff w) else acc
      else acc) (N, B)
    have hgetR : affGetP N aff r = N ∧ affGetB N aff r = B := by
      dsimp only [affGetP, affGetB]; rw [hrootAff r hrLt hcr]; exact ⟨rfl, rfl⟩
    have hmpFold : ∀ (l : List ℕ), (∀ w ∈ l, w < N) → ∀ (init : ℕ × ℕ),
        (∃ vm < N, comp.getD vm N = r ∧ init = (affGetP N aff vm, affGetB N aff vm)) →
        let res := l.foldl (fun acc w =>
          if comp.getD w N == r then
            let pw := affGetP N aff w
            if pw < acc.1 then (pw, affGetB N aff w) else acc
          else acc) init
        (∃ vm < N, comp.getD vm N = r ∧ res = (affGetP N aff vm, affGetB N aff vm)) ∧
        res.1 ≤ init.1 ∧ (∀ w ∈ l, comp.getD w N = r → res.1 ≤ affGetP N aff w) := by
      intro l; induction l with
      | nil => intro _ init hi; exact ⟨hi, le_rfl, fun _ h => by cases h⟩
      | cons w0 rest ihM =>
        intro hl init hi
        have hw0Lt : w0 < N := hl w0 List.mem_cons_self
        have hrestLt : ∀ w ∈ rest, w < N := fun w hw => hl w (List.mem_cons_of_mem _ hw)
        let init1 := if comp.getD w0 N == r then
          if affGetP N aff w0 < init.1 then (affGetP N aff w0, affGetB N aff w0) else init else init
        have hi1 : ∃ vm < N, comp.getD vm N = r ∧ init1 = (affGetP N aff vm, affGetB N aff vm) := by
          dsimp only [init1]; split_ifs with hc hlt
          · exact ⟨w0, hw0Lt, beq_iff_eq.mp hc, rfl⟩
          · exact hi
          · exact hi
        obtain ⟨hvm, hle1, hminR⟩ := ihM hrestLt init1 hi1
        refine ⟨hvm, hle1.trans (by dsimp only [init1]; split_ifs <;> omega), fun w hw hcw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hrest
        · refine hle1.trans ?_
          dsimp only [init1]; simp only [beq_iff_eq.mpr hcw, ↓reduceIte]; split_ifs <;> omega
        · exact hminR w hrest hcw
    obtain ⟨⟨vm, hvmLt, hvmC, hmpEq⟩, hmpLeN, hmpMin⟩ :=
      hmpFold (List.range N) (fun w hw => List.mem_range.mp hw) (N, B)
        ⟨r, hrLt, hcr, Prod.ext hgetR.1.symm hgetR.2.symm⟩
    set pm := minPair.1
    set sBm := minPair.2
    have hpmEq : pm = affGetP N aff vm := congrArg Prod.fst hmpEq
    have hsBmEq : sBm = affGetB N aff vm := congrArg Prod.snd hmpEq
    set k := N - pm
    set powK := 2 ^ k
    set qB := sBm / 2 ^ pm
    set Xr := (powK - qB % powK) + B
    have hpowSplit : powN = 2 ^ pm * powK := by
      dsimp only [powN, powK, k]; rw [← Nat.pow_add]; congr 1; omega
    have hpowKLe : powK ≤ powN := Nat.pow_le_pow_right (by omega) (by omega)
    obtain ⟨_, _, _, hvmEqn⟩ := hgetP vm hvmLt
    rw [hvmC, ← hpmEq, ← hsBmEq] at hvmEqn
    have hdvdBm : 2 ^ pm ∣ sBm := by
      have h1 : 2 ^ pm ∣ powN * (H vm).val + B :=
        dvd_add (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hmpLeN) _) (hBdiv pm (by omega))
      have h2 : 2 ^ pm ∣ 2 ^ pm * (H r).val := dvd_mul_right _ _
      rw [hvmEqn] at h1; exact (Nat.dvd_add_right h2).mp h1
    have hmulQB : 2 ^ pm * qB = sBm := Nat.mul_div_cancel' hdvdBm
    have hBsplit : B = 2 ^ pm * (powK * ((N + 1) * 2 ^ (N + 2))) := by
      dsimp only [B, powK, k]; rw [superBias_eq]
      have h1 : 2 ^ (2 * N + 2) = 2 ^ pm * (2 ^ (N - pm) * 2 ^ (N + 2)) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rw [h1]; ring
    have hdvdHrQ : powK ∣ (H r).val + qB := by
      have hmul : 2 ^ pm * (powK * (H vm).val + powK * ((N + 1) * 2 ^ (N + 2))) =
          2 ^ pm * ((H r).val + qB) := by
        rw [mul_add, ← mul_assoc, ← hpowSplit, ← hBsplit, mul_add, hmulQB, hvmEqn]
      have heq := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ pm) hmul
      rw [← heq]; exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
    have hdvdXrQ : powK ∣ Xr + qB := by
      have hmodLt : qB % powK < powK := Nat.mod_lt qB (by positivity)
      have hdivMod : powK * (qB / powK) + qB % powK = qB := Nat.div_add_mod qB powK
      have hsum : Xr + qB = powK * (qB / powK + 1) + B := by
        rw [Nat.mul_add, mul_one]; dsimp only [Xr]; omega
      rw [hsum]; exact dvd_add (dvd_mul_right _ _) (hBdiv k (by omega))
    obtain ⟨c1, hc1⟩ := hdvdHrQ
    obtain ⟨c2, hc2⟩ := hdvdXrQ
    refine ⟨by dsimp only [Xr]; omega, fun v hv hcv => ?_, fun ⟨u, hu, hcu⟩ => ?_,
      fun e he hce => ?_, fun e he hce => ?_, fun e he hce => ?_⟩
    · obtain ⟨_, hbv1, _, hveqn⟩ := hgetP v hv
      rw [hcv] at hveqn
      have hpmLeV : pm ≤ affGetP N aff v := hmpMin v (List.mem_range.mpr hv) hcv
      have hge1 : 1 ≤ 2 ^ affGetP N aff v := Nat.one_le_pow _ _ (by omega)
      have hXrGeB : B ≤ Xr := Nat.le_add_left B _
      have hmulGe : B ≤ 2 ^ affGetP N aff v * Xr := le_trans hXrGeB (Nat.le_mul_of_pos_left Xr hge1)
      have hpowLeN : 2 ^ (2 * N) ≤ N * 2 ^ (2 * N) := Nat.le_mul_of_pos_left _ (by omega)
      have hnumGe : powN + B ≤ 2 ^ affGetP N aff v * Xr + affGetB N aff v := by omega
      refine ⟨by omega, ?_, by omega⟩
      have hpowVDvd : (powN : ℤ) ∣ (2 ^ affGetP N aff v : ℤ) * (powK : ℤ) := by
        have hnat : powN ∣ 2 ^ affGetP N aff v * powK := by
          rw [hpowSplit]; exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hpmLeV) powK
        exact_mod_cast hnat
      have hdiff : ((2 ^ affGetP N aff v * Xr + affGetB N aff v - B : ℕ) : ℤ) -
          ((powN * (H v).val : ℕ) : ℤ) =
          ((2 ^ affGetP N aff v : ℤ) * (powK : ℤ)) * ((c2 : ℤ) - (c1 : ℤ)) := by
        have h1' : ((2 ^ affGetP N aff v * Xr + affGetB N aff v - B : ℕ) : ℤ) =
            (2 ^ affGetP N aff v : ℤ) * (Xr : ℤ) + (affGetB N aff v : ℤ) - (B : ℤ) := by
          rw [Nat.cast_sub (by omega : B ≤ 2 ^ affGetP N aff v * Xr + affGetB N aff v)]
          push_cast; ring
        have h2' : ((powN * (H v).val : ℕ) : ℤ) =
            (2 ^ affGetP N aff v : ℤ) * ((H r).val : ℤ) + (affGetB N aff v : ℤ) - (B : ℤ) := by
          have hz := congrArg (Nat.cast (R := ℤ)) hveqn
          push_cast at hz ⊢; linarith
        have h3' : (Xr : ℤ) - ((H r).val : ℤ) = (powK : ℤ) * ((c2 : ℤ) - (c1 : ℤ)) := by
          have ha' : ((H r).val : ℤ) + (qB : ℤ) = (powK : ℤ) * (c1 : ℤ) := by exact_mod_cast hc1
          have hb' : (Xr : ℤ) + (qB : ℤ) = (powK : ℤ) * (c2 : ℤ) := by exact_mod_cast hc2
          linarith
        rw [h1', h2']
        calc
          (2 ^ affGetP N aff v : ℤ) * (Xr : ℤ) + (affGetB N aff v : ℤ) - (B : ℤ) -
              ((2 ^ affGetP N aff v : ℤ) * ((H r).val : ℤ) + (affGetB N aff v : ℤ) - (B : ℤ)) =
              (2 ^ affGetP N aff v : ℤ) * ((Xr : ℤ) - ((H r).val : ℤ)) := by ring
          _ = ((2 ^ affGetP N aff v : ℤ) * (powK : ℤ)) * ((c2 : ℤ) - (c1 : ℤ)) := by rw [h3']; ring
      have hdvdZ : (powN : ℤ) ∣ ((2 ^ affGetP N aff v * Xr + affGetB N aff v - B : ℕ) : ℤ) := by
        have hA : (powN : ℤ) ∣ ((2 ^ affGetP N aff v * Xr + affGetB N aff v - B : ℕ) : ℤ) -
            ((powN * (H v).val : ℕ) : ℤ) := by
          rw [hdiff]; exact dvd_mul_of_dvd_left hpowVDvd _
        have hB' : (powN : ℤ) ∣ ((powN * (H v).val : ℕ) : ℤ) := by
          exact_mod_cast dvd_mul_right powN (H v).val
        simpa using dvd_add hA hB'
      exact Int.ofNat_dvd.mp hdvdZ
    · exfalso
      have hnone := List.find?_eq_none.mp ho1 u hu
      exact hnone (beq_iff_eq.mpr hcu)
    · have ⟨h1e, h2e⟩ := heqE e he
      have hce2 : comp.getD e.2 N = r :=
        (hcompEq e.1 e.2 1 (.step (.refl e.1 h1e) h2e
          (.inl (List.mem_append_left _ (List.mem_append_left _ he))))).symm.trans hce
      have hpEq : affGetP N aff e.1 = affGetP N aff e.2 := by
        have hnone := List.find?_eq_none.mp ho2 e he
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, not_and,
          not_not] at hnone
        exact hnone hce
      obtain ⟨_, _, _, heq1⟩ := hgetP e.1 h1e
      obtain ⟨_, _, _, heq2⟩ := hgetP e.2 h2e
      rw [hce] at heq1; rw [hce2] at heq2
      have hBsame : affGetB N aff e.2 = affGetB N aff e.1 := by
        rw [hHEq e he] at heq2; rw [hpEq] at heq1; omega
      rw [hpEq, hBsame]
    · have ⟨h1e, h2e⟩ := hincE e he
      have hce2 : comp.getD e.2 N = r :=
        (hcompEq e.1 e.2 1 (.step (.refl e.1 h1e) h2e
          (.inl (List.mem_append_left _ (List.mem_append_right _ he))))).symm.trans hce
      have hpEq : affGetP N aff e.1 = affGetP N aff e.2 := by
        have hnone := List.find?_eq_none.mp ho3 e he
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, not_and,
          not_not] at hnone
        exact hnone hce
      obtain ⟨_, _, _, heq1⟩ := hgetP e.1 h1e
      obtain ⟨_, _, _, heq2⟩ := hgetP e.2 h2e
      rw [hce] at heq1; rw [hce2] at heq2
      have hBinc : affGetB N aff e.2 = affGetB N aff e.1 + powN := by
        rw [hHInc e he, Nat.mul_add, mul_one] at heq2; rw [hpEq] at heq1; omega
      rw [hpEq, hBinc]; omega
    · have ⟨h1e, h2e⟩ := hdblE e he
      have hce2 : comp.getD e.2 N = r :=
        (hcompEq e.1 e.2 1 (.step (.refl e.1 h1e) h2e
          (.inl (List.mem_append_right _ he)))).symm.trans hce
      have hpEq : affGetP N aff e.1 + 1 = affGetP N aff e.2 := by
        have hnone := List.find?_eq_none.mp ho4 e he
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, not_and,
          not_not] at hnone
        exact hnone hce
      obtain ⟨_, _, _, heq1⟩ := hgetP e.1 h1e
      obtain ⟨_, _, _, heq2⟩ := hgetP e.2 h2e
      rw [hce] at heq1; rw [hce2] at heq2
      have h2p : 2 ^ (affGetP N aff e.1 + 1) = 2 * 2 ^ affGetP N aff e.1 := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hBdbl : affGetB N aff e.2 + B = 2 * affGetB N aff e.1 := by
        rw [hHDbl e he, mul_left_comm powN 2, ← hpEq, h2p, mul_assoc] at heq2; omega
      rw [← hpEq, add_assoc, hBdbl]

private theorem rootValBin_spec (N : ℕ) (origs : List ℕ) (eqE incE dblE : List (ℕ × ℕ))
    (horig : ∀ u ∈ origs, u < N)
    (heqE : ∀ e ∈ eqE, e.1 < N ∧ e.2 < N)
    (hincE : ∀ e ∈ incE, e.1 < N ∧ e.2 < N)
    (hdblE : ∀ e ∈ dblE, e.1 < N ∧ e.2 < N)
    (H : ℕ → ℕ+)
    (hHO : ∀ u ∈ origs, (H u).val = 1)
    (hHEq : ∀ e ∈ eqE, (H e.2).val = (H e.1).val)
    (hHInc : ∀ e ∈ incE, (H e.2).val = (H e.1).val + 1)
    (hHDbl : ∀ e ∈ dblE, (H e.2).val = 2 * (H e.1).val)
    (r : ℕ) (hrLt : r < N) (hcr : (compRoots N (eqE ++ incE ++ dblE)).getD r N = r) :
    let comp := compRoots N (eqE ++ incE ++ dblE)
    let aff := affOffsets N eqE incE dblE comp
    let B := superBias N
    let powN := 2 ^ N
    let Xr := rootValBin N origs eqE incE dblE comp aff r
    Xr ≤ 4 * B + powN ∧
    (∀ v < N, comp.getD v N = r →
      powN ≤ 2 ^ affGetP N aff v * Xr + affGetB N aff v - B ∧
      powN ∣ 2 ^ affGetP N aff v * Xr + affGetB N aff v - B ∧
      B ≤ 2 ^ affGetP N aff v * Xr + affGetB N aff v) ∧
    ((∃ u ∈ origs, comp.getD u N = r) → Xr = (H r).val) ∧
    (∀ e ∈ eqE, comp.getD e.1 N = r →
      2 ^ affGetP N aff e.2 * Xr + affGetB N aff e.2 =
        2 ^ affGetP N aff e.1 * Xr + affGetB N aff e.1) ∧
    (∀ e ∈ incE, comp.getD e.1 N = r →
      2 ^ affGetP N aff e.2 * Xr + affGetB N aff e.2 =
        2 ^ affGetP N aff e.1 * Xr + affGetB N aff e.1 + powN) ∧
    (∀ e ∈ dblE, comp.getD e.1 N = r →
      2 ^ affGetP N aff e.2 * Xr + affGetB N aff e.2 + B =
        2 ^ (affGetP N aff e.1 + 1) * Xr + 2 * affGetB N aff e.1) := by
  have hedgeLt : ∀ e ∈ eqE ++ incE ++ dblE, e.1 < N ∧ e.2 < N := by
    intro e he
    rcases List.mem_append.mp he with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact heqE e h1
      · exact hincE e h2
    · exact hdblE e h3
  obtain ⟨_, _, _, hcompEq⟩ := compRoots_spec N (eqE ++ incE ++ dblE) hedgeLt
  obtain ⟨hrootAff, haffSpec⟩ :=
    affOffsets_spec N eqE incE dblE heqE hincE hdblE H hHEq hHInc hHDbl
  exact rootValBin_of_spec N origs eqE incE dblE _ _ horig heqE hincE hdblE H hHO hHEq hHInc hHDbl
    hcompEq hrootAff haffSpec r hrLt hcr

/-- Whenever a 1D super-grid constraint graph `(N, origs, eqE, incE, dblE)` admits a positive
solution `H : ℕ → ℕ+`, `solve1DBinary` produces a valid positive solution bounded by
`6 * (N + 1) * 2 ^ (3 * N + 2)`. -/
theorem solve1DBinary_spec (g : Graph1DBin)
    (horig : ∀ u ∈ g.2.1, u < g.1)
    (heqE : ∀ e ∈ g.2.2.1, e.1 < g.1 ∧ e.2 < g.1)
    (hincE : ∀ e ∈ g.2.2.2.1, e.1 < g.1 ∧ e.2 < g.1)
    (hdblE : ∀ e ∈ g.2.2.2.2, e.1 < g.1 ∧ e.2 < g.1)
    (H : ℕ → ℕ+)
    (hHO : ∀ u ∈ g.2.1, (H u).val = 1)
    (hHEq : ∀ e ∈ g.2.2.1, (H e.2).val = (H e.1).val)
    (hHInc : ∀ e ∈ g.2.2.2.1, (H e.2).val = (H e.1).val + 1)
    (hHDbl : ∀ e ∈ g.2.2.2.2, (H e.2).val = 2 * (H e.1).val) :
    let res := solve1DBinary g
    res.length = g.1 ∧
    (∀ v < g.1, 1 ≤ res.getD v 0 ∧ res.getD v 0 ≤ 6 * (g.1 + 1) * 2 ^ (3 * g.1 + 2)) ∧
    (∀ u ∈ g.2.1, res.getD u 0 = 1) ∧
    (∀ e ∈ g.2.2.1, res.getD e.2 0 = res.getD e.1 0) ∧
    (∀ e ∈ g.2.2.2.1, res.getD e.2 0 = res.getD e.1 0 + 1) ∧
    (∀ e ∈ g.2.2.2.2, res.getD e.2 0 = 2 * res.getD e.1 0) := by
  rcases g with ⟨N, origs, eqE, incE, dblE⟩
  dsimp only at horig heqE hincE hdblE hHO hHEq hHInc hHDbl ⊢
  set edges := eqE ++ incE ++ dblE
  set comp := compRoots N edges
  set aff := affOffsets N eqE incE dblE comp
  set B := superBias N
  set powN := 2 ^ N
  have hedgeLt : ∀ e ∈ edges, e.1 < N ∧ e.2 < N := by
    intro e he
    rcases List.mem_append.mp he with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact heqE e h1
      · exact hincE e h2
    · exact hdblE e h3
  obtain ⟨hcompLt, hcompReach, hcompMin, hcompEq⟩ := compRoots_spec N edges hedgeLt
  obtain ⟨_, haffSpec⟩ :=
    affOffsets_spec N eqE incE dblE heqE hincE hdblE H hHEq hHInc hHDbl
  have hcompIdem : ∀ v < N, comp.getD (comp.getD v N) N = comp.getD v N := by
    intro v hv
    set r := comp.getD v N
    have hrLt : r < N := hcompLt v hv
    obtain ⟨k, hr⟩ := hcompReach v hv
    exact le_antisymm (hcompMin r r 0 (.refl r hrLt))
      (by
        obtain ⟨kr, hrr⟩ := hcompReach r hrLt
        exact hcompMin (comp.getD r N) v _ (undirReach_trans hrr hr))
  have hresGet : ∀ v < N, (solve1DBinary (N, origs, eqE, incE, dblE)).getD v 0 =
      (2 ^ affGetP N aff v * rootValBin N origs eqE incE dblE comp aff (comp.getD v N) +
        affGetB N aff v - B) / powN := by
    intro v hv
    exact solve1DBinary_getD (N, origs, eqE, incE, dblE) hv
  refine ⟨solve1DBinary_length _, fun v hv => ?_, fun u hu => ?_, fun e he => ?_,
    fun e he => ?_, fun e he => ?_⟩
  · set r := comp.getD v N
    obtain ⟨hXrBd, hVSpec, _, _, _, _⟩ := rootValBin_spec N origs eqE incE dblE
      horig heqE hincE hdblE H hHO hHEq hHInc hHDbl r (hcompLt v hv) (hcompIdem v hv)
    obtain ⟨hgePow, _, _⟩ := hVSpec v hv rfl
    obtain ⟨hpvLe, _, hbvLe, _⟩ := haffSpec v hv
    change affGetP N aff v ≤ 2 * N at hpvLe
    change affGetB N aff v ≤ B + N * 2 ^ (2 * N) at hbvLe
    rw [hresGet v hv]
    refine ⟨Nat.div_pos hgePow (by positivity), ?_⟩
    have hpow2 : 2 ^ affGetP N aff v ≤ 2 ^ (2 * N) := Nat.pow_le_pow_right (by omega) hpvLe
    have hpowSplit : 2 ^ (2 * N) = powN * 2 ^ N := by
      dsimp only [powN]; rw [← Nat.pow_add]; congr 1; omega
    have hnumLe : 2 ^ affGetP N aff v * rootValBin N origs eqE incE dblE comp aff r +
        affGetB N aff v - B ≤ powN * (6 * (N + 1) * 2 ^ (3 * N + 2)) := by
      have h1 : 2 ^ affGetP N aff v * rootValBin N origs eqE incE dblE comp aff r ≤
          2 ^ (2 * N) * (4 * B + powN) := Nat.mul_le_mul hpow2 hXrBd
      have h2 : affGetB N aff v - B ≤ N * 2 ^ (2 * N) := by omega
      have h3 : 2 ^ (2 * N) * (4 * B + powN) + N * 2 ^ (2 * N) ≤
          powN * (6 * (N + 1) * 2 ^ (3 * N + 2)) := by
        rw [hpowSplit]
        have hB4 : 4 * B = 4 * (N + 1) * 2 ^ (2 * N + 2) := by
          dsimp only [B]; rw [superBias_eq]; ring
        have h3N : 2 ^ N * 2 ^ (2 * N + 2) = 2 ^ (3 * N + 2) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hlePow : 2 ^ N * (powN + N) ≤ 2 * (N + 1) * 2 ^ (3 * N + 2) := by
          have ha : powN ≤ 2 ^ (2 * N + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          have hb : N ≤ 2 ^ (2 * N + 2) :=
            le_trans (le_trans (Nat.le_succ N) (succ_le_two_pow N))
              (Nat.pow_le_pow_right (by omega) (by omega))
          calc
            2 ^ N * (powN + N) ≤ 2 ^ N * (2 * 2 ^ (2 * N + 2)) := Nat.mul_le_mul_left _ (by omega)
            _ = 2 * (2 ^ N * 2 ^ (2 * N + 2)) := by ring
            _ = 2 * 2 ^ (3 * N + 2) := by rw [h3N]
            _ ≤ 2 * (N + 1) * 2 ^ (3 * N + 2) :=
                Nat.mul_le_mul_right (2 ^ (3 * N + 2)) (by omega)
        calc
          powN * 2 ^ N * (4 * B + powN) + N * (powN * 2 ^ N) =
              powN * (2 ^ N * (4 * B) + 2 ^ N * (powN + N)) := by ring
          _ ≤ powN * (4 * (N + 1) * 2 ^ (3 * N + 2) + 2 * (N + 1) * 2 ^ (3 * N + 2)) := by
              refine Nat.mul_le_mul_left powN ?_
              have h4B : 2 ^ N * (4 * B) = 4 * (N + 1) * 2 ^ (3 * N + 2) := by
                rw [hB4]; calc
                  2 ^ N * (4 * (N + 1) * 2 ^ (2 * N + 2)) =
                      4 * (N + 1) * (2 ^ N * 2 ^ (2 * N + 2)) := by ring
                  _ = 4 * (N + 1) * 2 ^ (3 * N + 2) := by rw [h3N]
              omega
          _ = powN * (6 * (N + 1) * 2 ^ (3 * N + 2)) := by ring
      omega
    exact Nat.div_le_of_le_mul hnumLe
  · have huLt := horig u hu
    set r := comp.getD u N
    obtain ⟨_, _, hOrigEq, _, _, _⟩ := rootValBin_spec N origs eqE incE dblE
      horig heqE hincE hdblE H hHO hHEq hHInc hHDbl r (hcompLt u huLt) (hcompIdem u huLt)
    have hXr : rootValBin N origs eqE incE dblE comp aff r = (H r).val := hOrigEq ⟨u, hu, rfl⟩
    obtain ⟨_, _, _, hueqn⟩ := haffSpec u huLt
    change powN * (H u).val + B = 2 ^ affGetP N aff u * (H r).val + affGetB N aff u at hueqn
    rw [hHO u hu, mul_one] at hueqn
    rw [hresGet u huLt, hXr]
    have hsub : 2 ^ affGetP N aff u * (H r).val + affGetB N aff u - B = powN := by
      rw [← hueqn, Nat.add_sub_cancel]
    rw [hsub, Nat.div_self (by positivity)]
  · have ⟨h1, h2⟩ := heqE e he
    have hce : comp.getD e.2 N = comp.getD e.1 N :=
      hcompEq e.2 e.1 1 (.step (.refl e.2 h2) h1
        (.inr (List.mem_append_left _ (List.mem_append_left _ he))))
    set r := comp.getD e.1 N
    obtain ⟨_, _, _, hEqRel, _, _⟩ := rootValBin_spec N origs eqE incE dblE
      horig heqE hincE hdblE H hHO hHEq hHInc hHDbl r (hcompLt e.1 h1) (hcompIdem e.1 h1)
    rw [hresGet e.1 h1, hresGet e.2 h2, hce, hEqRel e he rfl]
  · have ⟨h1, h2⟩ := hincE e he
    have hce : comp.getD e.2 N = comp.getD e.1 N :=
      hcompEq e.2 e.1 1 (.step (.refl e.2 h2) h1
        (.inr (List.mem_append_left _ (List.mem_append_right _ he))))
    set r := comp.getD e.1 N
    obtain ⟨_, hVSpec, _, _, hIncRel, _⟩ := rootValBin_spec N origs eqE incE dblE
      horig heqE hincE hdblE H hHO hHEq hHInc hHDbl r (hcompLt e.1 h1) (hcompIdem e.1 h1)
    obtain ⟨_, _, hGeB⟩ := hVSpec e.1 h1 rfl
    change B ≤ 2 ^ affGetP N aff e.1 * rootValBin N origs eqE incE dblE comp aff r +
      affGetB N aff e.1 at hGeB
    rw [hresGet e.1 h1, hresGet e.2 h2, hce, hIncRel e he rfl]
    have hsub : 2 ^ affGetP N aff e.1 * rootValBin N origs eqE incE dblE comp aff r +
        affGetB N aff e.1 + powN - B =
        (2 ^ affGetP N aff e.1 * rootValBin N origs eqE incE dblE comp aff r +
          affGetB N aff e.1 - B) + powN := by
      omega
    rw [hsub, Nat.add_div_right _ (by positivity)]
  · have ⟨h1, h2⟩ := hdblE e he
    have hce : comp.getD e.2 N = comp.getD e.1 N :=
      hcompEq e.2 e.1 1 (.step (.refl e.2 h2) h1 (.inr (List.mem_append_right _ he)))
    set r := comp.getD e.1 N
    obtain ⟨_, hVSpec, _, _, _, hDblRel⟩ := rootValBin_spec N origs eqE incE dblE
      horig heqE hincE hdblE H hHO hHEq hHInc hHDbl r (hcompLt e.1 h1) (hcompIdem e.1 h1)
    obtain ⟨_, hdvd1, hGeB1⟩ := hVSpec e.1 h1 rfl
    change powN ∣ 2 ^ affGetP N aff e.1 * rootValBin N origs eqE incE dblE comp aff r +
      affGetB N aff e.1 - B at hdvd1
    change B ≤ 2 ^ affGetP N aff e.1 * rootValBin N origs eqE incE dblE comp aff r +
      affGetB N aff e.1 at hGeB1
    rw [hresGet e.1 h1, hresGet e.2 h2, hce]
    have hrel : 2 ^ affGetP N aff e.2 * rootValBin N origs eqE incE dblE comp aff r +
        affGetB N aff e.2 + B =
        2 ^ (affGetP N aff e.1 + 1) * rootValBin N origs eqE incE dblE comp aff r +
          2 * affGetB N aff e.1 := hDblRel e he rfl
    have h2p : 2 ^ (affGetP N aff e.1 + 1) = 2 * 2 ^ affGetP N aff e.1 := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2p, mul_assoc] at hrel
    have hsub : 2 ^ affGetP N aff e.2 * rootValBin N origs eqE incE dblE comp aff r +
        affGetB N aff e.2 - B =
        2 * (2 ^ affGetP N aff e.1 * rootValBin N origs eqE incE dblE comp aff r +
          affGetB N aff e.1 - B) := by
      omega
    rw [hsub]
    obtain ⟨q1, hq1⟩ := hdvd1
    rw [hq1, ← mul_assoc, mul_comm 2 powN, mul_assoc,
      Nat.mul_div_cancel_left _ (by positivity), Nat.mul_div_cancel_left _ (by positivity)]

end SuperGridCoordSolvers1DSpec

end Papers.arxiv_2504_04639
