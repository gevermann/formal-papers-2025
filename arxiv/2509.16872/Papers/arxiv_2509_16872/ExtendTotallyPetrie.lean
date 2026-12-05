module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saintan Wu, Sen-Peng Eu, Kuo-Han Ku,
   Yu-Sheng Shih, "Combinatorial proofs of Petrie Pieri rule and Plethystic Pieri rule",
   arXiv:2509.16872, https://arxiv.org/abs/2509.16872v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16872.AbacusPetrie
public import Papers.arxiv_2509_16872.CyclePetrie

/-!
# Realizing Totally Petrie Matrices as $k$-Petrie Matrices

Formalizes Section 8.1 (`\label{prop:extendTotallyPetrie}`, `L2118` and `L1659`) of
Wu--Eu--Ku--Shih (`arXiv:2509.16872v2`): every $k$-Petrie matrix `petrieBlockMatrix k lam mu n`
is totally Petrie, and conversely every `m × n` or square `n × n` totally Petrie matrix is
realized as a (submatrix of a) `petrieBlockMatrix k lam mu` for some `1 ≤ k` and Young diagrams
`lam, mu`.

## Main declarations

* `isTotallyPetrie_petrieBlockMatrix`: every `petrieBlockMatrix k lam mu n` is totally Petrie.
* `exists_youngDiagram_petrieBlock_of_isTotallyPetrie`: entrywise realization of an `m × n`
  totally Petrie matrix via `lam.intBetaNumber` and `mu.intBetaNumber`.
* `exists_petrieBlockMatrix_eq_of_isTotallyPetrie`: square realization
  `P = petrieBlockMatrix k lam mu n` (`prop:extendTotallyPetrie`).
* `exists_submatrix_petrieBlockMatrix_eq_of_isTotallyPetrie`: rectangular submatrix realization
  inside `petrieBlockMatrix k lam mu (max m n)`.

## Source correspondence

Source: `Rev1-Petri.tex` (`arXiv:2509.16872v2`):
* `\label{prop:extendTotallyPetrie}` (§8.1, `L2118` and `L1659`):
  `isTotallyPetrie_petrieBlockMatrix`,
  `exists_youngDiagram_petrieBlock_of_isTotallyPetrie`,
  `exists_petrieBlockMatrix_eq_of_isTotallyPetrie`,
  `exists_submatrix_petrieBlockMatrix_eq_of_isTotallyPetrie`.
-/

public section

namespace Papers.arxiv_2509_16872

open Finset

section ExtendTotallyPetrie
/-! ### §8.1 Realizing Totally Petrie Matrices as `petrieBlockMatrix` -/

/-- Every `k`-Petrie block matrix `petrieBlockMatrix k lam mu n` is totally Petrie (`L1659`). -/
theorem isTotallyPetrie_petrieBlockMatrix (k : ℕ) (lam mu : YoungDiagram) (n : ℕ) :
    IsTotallyPetrie (petrieBlockMatrix k lam mu n) :=
  (isTotallyPetrie_iff _).mpr ⟨petrieBlockMatrix_mem_zero_one k lam mu n,
    fun _ _ h ↦ petrieBlockMatrix_zero_upperRight_or_lowerLeft k lam mu n h⟩

private theorem strictAnti_fin_cons {m : ℕ} {x₀ : ℤ} {x' : Fin m → ℤ} (hx' : StrictAnti x')
    (h0 : ∀ h : 0 < m, x' ⟨0, h⟩ < x₀) : StrictAnti (Fin.cons x₀ x') := by
  intro a b hab
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => exact (lt_irrefl _ hab).elim
    | succ j => exact (hx'.antitone (Nat.zero_le _)).trans_lt (h0 j.pos)
  | succ i =>
    cases b using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hab).elim
    | succ j => exact hx' (Fin.succ_lt_succ_iff.mp hab)

private theorem row_zero_eq_one_iff_le {m' n' : ℕ}
    {P : Matrix (Fin (m' + 1)) (Fin (n' + 1)) ℤ} (hP : IsTotallyPetrie P) (h00 : P 0 0 = 1) :
    ∃ jmax : Fin (n' + 1), P 0 jmax = 1 ∧ ∀ j : Fin (n' + 1), P 0 j = 1 ↔ j ≤ jmax := by
  obtain ⟨hP01, hPquad⟩ := (isTotallyPetrie_iff P).mp hP
  let S₀ : Finset (Fin (n' + 1)) := univ.filter fun j ↦ P 0 j = 1
  have h0S : (0 : Fin (n' + 1)) ∈ S₀ := mem_filter.mpr ⟨mem_univ 0, h00⟩
  refine ⟨S₀.max' ⟨0, h0S⟩, (mem_filter.mp (S₀.max'_mem ⟨0, h0S⟩)).2, fun j ↦ ?_⟩
  refine ⟨fun hj ↦ S₀.le_max' j (mem_filter.mpr ⟨mem_univ j, hj⟩), fun hle ↦ ?_⟩
  refine (hP01 0 j).elim (fun h0 ↦ False.elim ?_) id
  rcases hPquad 0 j h0 with hNE | hSW
  · have := hNE 0 le_rfl (S₀.max' ⟨0, h0S⟩) hle
    have := (mem_filter.mp (S₀.max'_mem ⟨0, h0S⟩)).2; omega
  · have := hSW 0 le_rfl 0 (Fin.zero_le j); omega

private theorem exists_strictAnti_petrieBounds_rowSuccOne {m'' n' : ℕ}
    {P : Matrix (Fin (m'' + 2)) (Fin (n' + 1)) ℤ} (hP : IsTotallyPetrie P)
    (h10 : P (Fin.succ 0) 0 = 1) {jmax : Fin (n' + 1)} (hrow0 : ∀ j, P 0 j = 1 ↔ j ≤ jmax)
    {k' : ℕ} {x' : Fin (m'' + 1) → ℤ} {y' : Fin (n' + 1) → ℤ}
    (hk' : 1 ≤ k') (hx' : StrictAnti x') (hy' : StrictAnti y')
    (hIH : ∀ (i : Fin (m'' + 1)) (j : Fin (n' + 1)),
      P i.succ j = if y' j < x' i ∧ x' i < y' j + (k' : ℤ) then 1 else 0) :
    ∃ (k : ℕ) (x : Fin (m'' + 2) → ℤ) (y : Fin (n' + 1) → ℤ),
      1 ≤ k ∧ StrictAnti x ∧ StrictAnti y ∧
      ∀ i j, P i j = if y j < x i ∧ x i < y j + (k : ℤ) then 1 else 0 := by
  obtain ⟨hP01, hPquad⟩ := (isTotallyPetrie_iff P).mp hP
  have h1_one : ∀ j ≤ jmax, P (Fin.succ 0) j = 1 := fun j hj ↦
    (hP01 (Fin.succ 0) j).elim (fun h0 ↦ False.elim <| by
      have h0j : P 0 j = 1 := (hrow0 j).mpr hj
      rcases hPquad (Fin.succ 0) j h0 with hNE | hSW
      · have := hNE 0 (Fin.zero_le _) j le_rfl; omega
      · have := hSW (Fin.succ 0) le_rfl 0 (Fin.zero_le j); omega) id
  have h1_jmax : y' jmax < x' 0 ∧ x' 0 < y' jmax + (k' : ℤ) := by
    have h1 := h1_one jmax le_rfl; rw [hIH 0 jmax] at h1
    by_contra hnot; rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)] at h1; omega
  have h1_0 : y' 0 < x' 0 := by
    have h1 := h10; rw [hIH 0 0] at h1
    by_contra hnot; rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h.1).elim)] at h1; omega
  let x₀ : ℤ := if hb : jmax.1 + 1 < n' + 1
    then max (2 * x' 0) (max (2 * y' 0) (2 * y' ⟨jmax.1 + 1, hb⟩ + 2 * (k' : ℤ))) + 1
    else 2 * x' 0 + 1
  have hx₀_lt : 2 * x' 0 < x₀ := by dsimp only [x₀]; split_ifs <;> omega
  have h0_iff : ∀ j : Fin (n' + 1),
      j ≤ jmax ↔ 2 * y' j < x₀ ∧ x₀ < 2 * y' j + 2 * (k' : ℤ) := fun j ↦ by
    have hy0 : y' j ≤ y' 0 := hy'.antitone (Fin.zero_le j)
    have hylt : 2 * y' j < x₀ := by omega
    by_cases hb : jmax.1 + 1 < n' + 1
    · let jb : Fin (n' + 1) := ⟨jmax.1 + 1, hb⟩
      have hjb_lt : y' jb < y' jmax := hy' (Fin.mk_lt_mk.mpr (Nat.lt_succ_self jmax.1))
      have hx₀_eq : x₀ = max (2 * x' 0) (max (2 * y' 0) (2 * y' jb + 2 * (k' : ℤ))) + 1 := by
        dsimp only [x₀]; exact dite_eq_left hb
      refine ⟨fun hj ↦ ⟨hylt, ?_⟩, fun ⟨_, _⟩ ↦ ?_⟩
      · have hyj : y' jmax ≤ y' j := hy'.antitone hj; omega
      · by_contra hnot
        have hjbj : jb ≤ j := Fin.le_def.mpr (Nat.succ_le_of_lt (not_le.mp hnot))
        have hyj : y' j ≤ y' jb := hy'.antitone hjbj; omega
    · have hjle : j ≤ jmax := Fin.le_def.mpr (by have := j.isLt; omega)
      have hyj : y' jmax ≤ y' j := hy'.antitone hjle
      have hx₀_eq : x₀ = 2 * x' 0 + 1 := by
        dsimp only [x₀]; exact dite_eq_right hb
      exact ⟨fun _ ↦ ⟨hylt, by omega⟩, fun _ ↦ hjle⟩
  refine ⟨2 * k', Fin.cons x₀ (fun i ↦ 2 * x' i), fun j ↦ 2 * y' j, by omega,
    strictAnti_fin_cons (fun _ _ h ↦ by have := hx' h; omega) (fun _ ↦ hx₀_lt),
    fun _ _ h ↦ by have := hy' h; dsimp only; omega, fun i j ↦ ?_⟩
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero]
    rcases hP01 0 j with h0 | h1
    · rw [h0]; symm; rw [ite_eq_right_iff]; intro hcond
      have := (hrow0 j).mpr ((h0_iff j).mpr hcond); omega
    · rw [h1]; symm; rw [ite_eq_left_iff]; intro hnot
      exact (hnot ((h0_iff j).mp ((hrow0 j).mp h1))).elim
  | succ i' =>
    rw [Fin.cons_succ, hIH i' j]; split_ifs with h1 h2 h2 <;> first | rfl | (dsimp only at *; omega)

private theorem exists_strictAnti_petrieBounds_of_isTotallyPetrie :
    ∀ N : ℕ, ∀ {m n : ℕ}, m + n = N → ∀ (P : Matrix (Fin m) (Fin n) ℤ),
      IsTotallyPetrie P →
      ∃ (k : ℕ) (x : Fin m → ℤ) (y : Fin n → ℤ),
        1 ≤ k ∧ StrictAnti x ∧ StrictAnti y ∧
        ∀ i j, P i j = if y j < x i ∧ x i < y j + (k : ℤ) then 1 else 0 := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro m n hmn P hP
    cases m with
    | zero =>
      exact ⟨1, Fin.elim0, fun j ↦ -(j : ℤ), le_rfl, fun i ↦ i.elim0,
        fun a b hab ↦ by have : (a : ℕ) < (b : ℕ) := hab; dsimp only; omega, fun i ↦ i.elim0⟩
    | succ m' =>
      cases n with
      | zero =>
        exact ⟨1, fun i ↦ -(i : ℤ), Fin.elim0, le_rfl,
          fun a b hab ↦ by have : (a : ℕ) < (b : ℕ) := hab; dsimp only; omega,
          fun j ↦ j.elim0, fun _ j ↦ j.elim0⟩
      | succ n' =>
        by_cases hrow0 : ∀ j : Fin (n' + 1), P 0 j = 0
        · obtain ⟨k, x', y, hk, hx', hy, hIH⟩ := ih (m' + (n' + 1)) (by omega) rfl
            (P.submatrix Fin.succ id) (hP.submatrix Fin.strictMono_succ.monotone monotone_id)
          let x₀ : ℤ := max (if h : 0 < m' then x' ⟨0, h⟩ else 0) (y 0 + (k : ℤ)) + 1
          refine ⟨k, Fin.cons x₀ x', y, hk,
            strictAnti_fin_cons hx' (fun h ↦ by dsimp only [x₀]; split_ifs; omega),
            hy, fun i j ↦ ?_⟩
          cases i using Fin.cases with
          | zero =>
            have hy0 : y j ≤ y 0 := hy.antitone (Fin.zero_le j)
            rw [Fin.cons_zero, hrow0 j]; symm; rw [ite_eq_right_iff]; dsimp only [x₀]; omega
          | succ i' => simpa [Fin.cons_succ] using hIH i' j
        · by_cases hcol0 : ∀ i : Fin (m' + 1), P i 0 = 0
          · obtain ⟨k, x, y', hk, hx, hy', hIH⟩ := ih ((m' + 1) + n') (by omega) rfl
              (P.submatrix id Fin.succ) (hP.submatrix monotone_id Fin.strictMono_succ.monotone)
            let y₀ : ℤ := max (if h : 0 < n' then y' ⟨0, h⟩ else 0) (x 0) + 1
            refine ⟨k, x, Fin.cons y₀ y', hk, hx,
              strictAnti_fin_cons hy' (fun h ↦ by dsimp only [y₀]; split_ifs; omega),
              fun i j ↦ ?_⟩
            cases j using Fin.cases with
            | zero =>
              have hx0 : x i ≤ x 0 := hx.antitone (Fin.zero_le i)
              rw [Fin.cons_zero, hcol0 i]; symm; rw [ite_eq_right_iff]; dsimp only [y₀]; omega
            | succ j' => simpa [Fin.cons_succ] using hIH i j'
          · push Not at hrow0 hcol0
            obtain ⟨j₁, hj₁⟩ := hrow0; obtain ⟨i₁, hi₁⟩ := hcol0
            have ⟨hP01, hPquad⟩ := (isTotallyPetrie_iff P).mp hP
            have h00 : P 0 0 = 1 := (hP01 0 0).elim (fun h0 ↦ False.elim <| by
              rcases hPquad 0 0 h0 with hNE | hSW
              · exact hj₁ (hNE 0 le_rfl j₁ (Fin.zero_le j₁))
              · exact hi₁ (hSW i₁ (Fin.zero_le i₁) 0 le_rfl)) id
            obtain ⟨jmax, _, hjmax_iff⟩ := row_zero_eq_one_iff_le hP h00
            cases m' with
            | zero =>
              let b₀ : ℕ := jmax.1 + 1
              refine ⟨2 * b₀, fun _ ↦ 1, fun j ↦ -2 * (j : ℤ), by dsimp only [b₀]; omega,
                fun a b h ↦ by omega,
                fun a b h ↦ by have : (a : ℕ) < (b : ℕ) := h; dsimp only; omega,
                fun i j ↦ ?_⟩
              rw [Fin.eq_zero i]
              rcases hP01 0 j with h0 | h1
              · rw [h0]; symm; rw [ite_eq_right_iff]; intro hcond
                have : j ≤ jmax := Fin.le_def.mpr (by dsimp only [b₀] at hcond; omega)
                have := (hjmax_iff j).mpr this; omega
              · rw [h1]; symm; rw [ite_eq_left_iff]; intro hnot; exfalso; apply hnot
                have : j ≤ jmax := (hjmax_iff j).mp h1
                have : (j : ℕ) ≤ jmax.1 := this; dsimp only [b₀]; omega
            | succ m'' =>
              rcases hP01 (Fin.succ 0) 0 with h10 | h10
              · have hcol0_succ : ∀ i' : Fin (m'' + 1), P i'.succ 0 = 0 := fun i' ↦
                  (hP01 i'.succ 0).elim id fun h1 ↦ False.elim <| by
                    rcases hPquad (Fin.succ 0) 0 h10 with hNE | hSW
                    · have := hNE 0 (Fin.zero_le _) 0 le_rfl; omega
                    · have := hSW i'.succ (Fin.succ_le_succ_iff.mpr (Fin.zero_le _)) 0 le_rfl
                      omega
                cases n' with
                | zero =>
                  refine ⟨2, fun i ↦ -2 * (i : ℤ), fun _ ↦ -1, by omega,
                    fun a b h ↦ by have : (a : ℕ) < (b : ℕ) := h; dsimp only; omega,
                    fun a b h ↦ by omega, fun i j ↦ ?_⟩
                  rw [Fin.eq_zero j]
                  cases i using Fin.cases with
                  | zero => simpa using h00
                  | succ i' =>
                    have hi' : 0 < (i'.succ : ℕ) := Fin.succ_pos i'
                    rw [hcol0_succ i']; symm; rw [ite_eq_right_iff]; dsimp only; omega
                | succ n'' =>
                  rcases hP01 0 (Fin.succ 0) with h01 | h01
                  · have hrow0_succ : ∀ j' : Fin (n'' + 1), P 0 j'.succ = 0 := fun j' ↦
                      (hP01 0 j'.succ).elim id fun h1 ↦ False.elim <| by
                        rcases hPquad 0 (Fin.succ 0) h01 with hNE | hSW
                        · have := hNE 0 le_rfl j'.succ
                            (Fin.succ_le_succ_iff.mpr (Fin.zero_le _))
                          omega
                        · have := hSW 0 le_rfl 0 (Fin.zero_le _); omega
                    obtain ⟨k', x', y', hk', hx', hy', hIH⟩ :=
                      ih ((m'' + 1) + (n'' + 1)) (by omega) rfl (P.submatrix Fin.succ Fin.succ)
                        (hP.submatrix Fin.strictMono_succ.monotone Fin.strictMono_succ.monotone)
                    let y₀ : ℤ := max (2 * x' 0) (2 * y' 0 + 2 * (k' : ℤ)) + 1
                    let x₀ : ℤ := y₀ + 1
                    refine ⟨2 * k', Fin.cons x₀ (fun i ↦ 2 * x' i),
                      Fin.cons y₀ (fun j ↦ 2 * y' j), by omega,
                      strictAnti_fin_cons (fun _ _ h ↦ by have := hx' h; omega)
                        (fun _ ↦ by dsimp only [x₀, y₀]; change 2 * x' 0 < _; omega),
                      strictAnti_fin_cons (fun _ _ h ↦ by have := hy' h; omega)
                        (fun _ ↦ by dsimp only [y₀]; change 2 * y' 0 < _; omega), fun i j ↦ ?_⟩
                    cases i using Fin.cases with
                    | zero =>
                      cases j using Fin.cases with
                      | zero =>
                        rw [Fin.cons_zero, Fin.cons_zero, h00]; symm; rw [ite_eq_left_iff]
                        dsimp only [x₀]; omega
                      | succ j' =>
                        have hy0 : y' j' ≤ y' 0 := hy'.antitone (Fin.zero_le j')
                        rw [Fin.cons_zero, Fin.cons_succ, hrow0_succ j']
                        symm; rw [ite_eq_right_iff]; dsimp only [x₀, y₀]; omega
                    | succ i' =>
                      cases j using Fin.cases with
                      | zero =>
                        have hx0 : x' i' ≤ x' 0 := hx'.antitone (Fin.zero_le i')
                        rw [Fin.cons_succ, Fin.cons_zero, hcol0_succ i']
                        symm; rw [ite_eq_right_iff]; dsimp only [y₀]; omega
                      | succ j' =>
                        simpa [Fin.cons_succ] using
                          (hIH i' j').trans (by split_ifs with h1 h2 h2 <;> first | rfl | omega)
                  · obtain ⟨k', x', y', hk', hx', hy', hIH⟩ :=
                      ih ((m'' + 2) + (n'' + 1)) (by omega) rfl (P.submatrix id Fin.succ)
                        (hP.submatrix monotone_id Fin.strictMono_succ.monotone)
                    have hy0x0 : y' 0 < x' 0 := by
                      have h1 := h01; have hIH00 := hIH 0 0
                      rw [Matrix.submatrix_apply, id_eq] at hIH00; rw [hIH00] at h1
                      by_contra hnot; rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h.1).elim)] at h1
                      omega
                    refine ⟨2 * k', fun i ↦ 2 * x' i,
                      Fin.cons (2 * x' 0 - 1) (fun j ↦ 2 * y' j), by omega,
                      fun _ _ h ↦ by have := hx' h; dsimp only; omega,
                      strictAnti_fin_cons (fun _ _ h ↦ by have := hy' h; omega)
                        (fun _ ↦ by change 2 * y' 0 < _; omega),
                      fun i j ↦ ?_⟩
                    cases j using Fin.cases with
                    | zero =>
                      cases i using Fin.cases with
                      | zero => rw [Fin.cons_zero, h00]; symm; rw [ite_eq_left_iff]; dsimp; omega
                      | succ i' =>
                        have hxlt : x' i'.succ < x' 0 := hx' (Fin.succ_pos i')
                        rw [Fin.cons_zero, hcol0_succ i']; symm; rw [ite_eq_right_iff]
                        dsimp only; omega
                    | succ j' =>
                      simpa [Fin.cons_succ] using
                        (hIH i j').trans (by split_ifs with h1 h2 h2 <;> first | rfl | omega)
              · obtain ⟨k', x', y', hk', hx', hy', hIH⟩ :=
                  ih ((m'' + 1) + (n' + 1)) (by omega) rfl (P.submatrix Fin.succ id)
                    (hP.submatrix Fin.strictMono_succ.monotone monotone_id)
                exact exists_strictAnti_petrieBounds_rowSuccOne hP h10 hjmax_iff hk' hx' hy' hIH

private theorem strictAnti_int_add_le {m : ℕ} {f : Fin m → ℤ} (hf : StrictAnti f) :
    ∀ {a b : ℕ} (ha : a < m) (hb : b < m), a ≤ b →
      f ⟨b, hb⟩ + (b : ℤ) ≤ f ⟨a, ha⟩ + (a : ℤ) := by
  intro a b ha hb hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have hlt := hf (show (⟨k, by omega⟩ : Fin m) < ⟨k + 1, hb⟩ from
      Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    have := ih (by omega)
    omega

/-- Any `m × n` totally Petrie matrix `P` is realized entrywise by the `k`-Petrie block condition
for two Young diagrams `lam, mu` with `lam.colLen 0 = m`, `mu.colLen 0 ≤ n`, and `1 ≤ k`. -/
theorem exists_youngDiagram_petrieBlock_of_isTotallyPetrie {m n : ℕ}
    {P : Matrix (Fin m) (Fin n) ℤ} (hP : IsTotallyPetrie P) :
    ∃ (k : ℕ) (lam mu : YoungDiagram),
      1 ≤ k ∧ lam.colLen 0 = m ∧ mu.colLen 0 ≤ n ∧
      ∀ (i : Fin m) (j : Fin n),
        P i j =
          if 0 ≤ lam.intBetaNumber i - mu.intBetaNumber j ∧
              lam.intBetaNumber i - mu.intBetaNumber j < (k : ℤ) then 1 else 0 := by
  obtain ⟨k, x, y, hk, hx, hy, hPeq⟩ :=
    exists_strictAnti_petrieBounds_of_isTotallyPetrie (m + n) rfl P hP
  let k' : ℕ := 2 * k - 1
  let x' : Fin m → ℤ := fun i ↦ 2 * x i
  let y' : Fin n → ℤ := fun j ↦ 2 * y j + 1
  have hx' : StrictAnti x' := fun _ _ h ↦ by have := hx h; dsimp only [x']; omega
  have hy' : StrictAnti y' := fun _ _ h ↦ by have := hy h; dsimp only [y']; omega
  let s₁ : ℤ := if hm : 0 < m then -(x' ⟨m - 1, Nat.sub_lt hm one_pos⟩ + ((m - 1 : ℕ) : ℤ)) + 1
    else 0
  let s₂ : ℤ := if hn : 0 < n then -(y' ⟨n - 1, Nat.sub_lt hn one_pos⟩ + ((n - 1 : ℕ) : ℤ)) else 0
  let C : ℤ := max s₁ s₂
  let fLam : Fin m → ℕ := fun i ↦ (x' i + C + (i : ℤ)).toNat
  let fMu : Fin n → ℕ := fun j ↦ (y' j + C + (j : ℤ)).toNat
  have hfLam : Antitone fLam := fun a b hab ↦ Int.toNat_le_toNat (by
    have := strictAnti_int_add_le hx' a.isLt b.isLt hab; simp only [Fin.eta] at this; omega)
  have hfMu : Antitone fMu := fun a b hab ↦ Int.toNat_le_toNat (by
    have := strictAnti_int_add_le hy' a.isLt b.isLt hab; simp only [Fin.eta] at this; omega)
  let lam := YoungDiagram.ofRowLensFin fLam hfLam
  let mu := YoungDiagram.ofRowLensFin fMu hfMu
  have hx_ge : ∀ i : Fin m, 1 ≤ x' i + C + (i : ℤ) := fun i ↦ by
    have hs₁ : s₁ = -(x' ⟨m - 1, Nat.sub_lt i.pos one_pos⟩ + ((m - 1 : ℕ) : ℤ)) + 1 := by
      dsimp only [s₁]; exact dite_eq_left i.pos
    have hadd := strictAnti_int_add_le hx' i.isLt (Nat.sub_lt i.pos one_pos)
      (Nat.le_sub_one_of_lt i.isLt)
    simp only [Fin.eta] at hadd
    have hs₁_le : s₁ ≤ C := le_max_left _ _
    omega
  have hy_ge : ∀ j : Fin n, 0 ≤ y' j + C + (j : ℤ) := fun j ↦ by
    have hs₂ : s₂ = -(y' ⟨n - 1, Nat.sub_lt j.pos one_pos⟩ + ((n - 1 : ℕ) : ℤ)) := by
      dsimp only [s₂]; exact dite_eq_left j.pos
    have hadd := strictAnti_int_add_le hy' j.isLt (Nat.sub_lt j.pos one_pos)
      (Nat.le_sub_one_of_lt j.isLt)
    simp only [Fin.eta] at hadd
    have hs₂_le : s₂ ≤ C := le_max_right _ _
    omega
  have hcolLam : lam.colLen 0 = m := by
    refine le_antisymm (YoungDiagram.colLen_zero_ofRowLensFin_le fLam hfLam) ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm; · exact Nat.zero_le _
    let iLast : Fin m := ⟨m - 1, Nat.sub_lt hm one_pos⟩
    have hpos : 0 < lam.rowLen (m - 1) := by
      rw [YoungDiagram.rowLen_ofRowLensFin fLam hfLam iLast]
      have := hx_ge iLast; dsimp only [fLam, iLast] at *; omega
    have hlt := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)
    omega
  have hbetaLam : ∀ i : Fin m, lam.intBetaNumber i = x' i + C := fun i ↦ by
    rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_ofRowLensFin fLam hfLam i]
    have := hx_ge i; dsimp only [fLam]; omega
  have hbetaMu : ∀ j : Fin n, mu.intBetaNumber j = y' j + C := fun j ↦ by
    rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_ofRowLensFin fMu hfMu j]
    have := hy_ge j; dsimp only [fMu]; omega
  refine ⟨k', lam, mu, by dsimp only [k']; omega, hcolLam,
    YoungDiagram.colLen_zero_ofRowLensFin_le fMu hfMu, fun i j ↦ ?_⟩
  rw [hPeq i j, hbetaLam i, hbetaMu j]
  split_ifs with h1 h2 h2 <;> first | rfl | (dsimp only [k', x', y'] at *; omega)

/-- **Proposition (`\label{prop:extendTotallyPetrie}`, §8.1)**: every `n × n` totally Petrie
matrix `P` equals `petrieBlockMatrix k lam mu n` for some `1 ≤ k` and Young diagrams `lam, mu`
with `lam.colLen 0 = n` and `mu.colLen 0 ≤ n`. -/
theorem exists_petrieBlockMatrix_eq_of_isTotallyPetrie {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsTotallyPetrie P) :
    ∃ (k : ℕ) (lam mu : YoungDiagram),
      1 ≤ k ∧ lam.colLen 0 = n ∧ mu.colLen 0 ≤ n ∧ P = petrieBlockMatrix k lam mu n := by
  obtain ⟨k, lam, mu, hk, hlam, hmu, hent⟩ :=
    exists_youngDiagram_petrieBlock_of_isTotallyPetrie hP
  exact ⟨k, lam, mu, hk, hlam, hmu, Matrix.ext fun i j ↦
    (hent i j).trans (petrieBlockMatrix_apply k lam mu n i j).symm⟩

/-- **Rectangular Realization (§8.1, `L1659`)**: any `m × n` totally Petrie matrix `P` is a
monotone leading submatrix of `petrieBlockMatrix k lam mu (max m n)` for some `1 ≤ k` and Young
diagrams `lam, mu` with `lam.colLen 0 = m` and `mu.colLen 0 ≤ n`. -/
theorem exists_submatrix_petrieBlockMatrix_eq_of_isTotallyPetrie {m n : ℕ}
    {P : Matrix (Fin m) (Fin n) ℤ} (hP : IsTotallyPetrie P) :
    ∃ (k : ℕ) (lam mu : YoungDiagram),
      1 ≤ k ∧ lam.colLen 0 = m ∧ mu.colLen 0 ≤ n ∧
      P = (petrieBlockMatrix k lam mu (max m n)).submatrix
        (Fin.castLE (le_max_left m n)) (Fin.castLE (le_max_right m n)) := by
  obtain ⟨k, lam, mu, hk, hlam, hmu, hent⟩ :=
    exists_youngDiagram_petrieBlock_of_isTotallyPetrie hP
  exact ⟨k, lam, mu, hk, hlam, hmu, Matrix.ext fun i j ↦ by
    rw [Matrix.submatrix_apply, petrieBlockMatrix_apply, Fin.val_castLE, Fin.val_castLE]
    exact hent i j⟩

end ExtendTotallyPetrie

end Papers.arxiv_2509_16872
