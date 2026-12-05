module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Sonwabile Mafunda,
   Sufiyan Mallu, "Proximity and radius in outerplanar graphs with bounded faces",
   arXiv:2508.10077, https://arxiv.org/abs/2508.10077, DOI:
   https://doi.org/10.1016/j.disc.2026.115250. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10077.ProximityBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Sharpness Constructions for Proximity in 2-Connected Outerplanar Graphs

Formalizes Example 3.1 of `arXiv:2508.10077` ("Proximity and radius in outerplanar graphs with
bounded faces" by Peter Dankelmann, Sonwabile Mafunda, and Sufiyan Mallu), proving that the
proximity upper bound of Theorem 3.7 is sharp up to an additive constant strictly less than `1 / 4`
for every maximum interior-face length `q ≥ 4`, under standard Lean axioms.

## Main declarations

- **Even maximum face length `q ≥ 4`**: `HnqEven`, `hasNoncrossingEdges_HnqEven`,
  `isOuterplanar_HnqEven`, `isVertexConnected_HnqEven`, `interiorFace_card_le_HnqEven`,
  `proximity_HnqEven`, `thm37Bound_sub_proximity_HnqEven_lt_quarter`.
- **Odd maximum face length `q ≥ 5` (refutation and sharp repair)**: `HnqOdd`,
  `hasNoncrossingEdges_HnqOdd`, `isOuterplanar_HnqOdd`, `isVertexConnected_HnqOdd`,
  `interiorFace_card_le_HnqOdd`, `claimedHnqOddFormula`, `proximity_HnqOdd_eq`,
  `proximity_HnqOdd_ne_claimed`, `thm37Bound_sub_proximity_HnqOdd_lt_quarter`.
-/

public section

namespace Papers.arxiv_2508_10077

open SimpleGraph

/-! ### Shared Metric, Contraction, and Face-Length Infrastructure -/

section SharedCore

private lemma fin_val_one {k : ℕ} (hk : 1 < k) [NeZero k] : (1 : Fin k).val = 1 := by
  change 1 % k = 1
  exact Nat.mod_eq_of_lt hk

private lemma isVertexConnected_two_of_cycleGraph_le {n : ℕ} (hn : 3 ≤ n)
    {G : SimpleGraph (Fin n)} (hle : cycleGraph n ≤ G) : G.IsVertexConnected 2 :=
  (IsHamiltonian.isVertexConnected_two (by simpa) (isHamiltonian_cycleGraph hn)).mono hle

private lemma cycleGraph_dist_le_of_contraction {n q : ℕ} (hq : 3 ≤ q)
    {G : SimpleGraph (Fin n)} (hconn : G.Connected) (π : Fin n → Fin q)
    (hπ : ∀ {u v}, G.Adj u v → (cycleGraph q).Adj (π u) (π v) ∨ π u = π v) (u v : Fin n) :
    (cycleGraph q).dist (π u) (π v) ≤ G.dist u v := by
  have hwalk : ∀ {a b : Fin n} (p : G.Walk a b),
      (cycleGraph q).dist (π a) (π b) ≤ p.length := by
    intro a b p
    induction p with
    | nil => simp
    | @cons x y z hxy p' ih =>
      simp only [Walk.length_cons]
      rcases hπ hxy with hadj | heq
      · have htri := (connected_cycleGraph (by omega : 1 ≤ q)).dist_triangle
          (u := π x) (v := π y) (w := π z)
        rw [(cycleGraph q).dist_eq_one_iff_adj.mpr hadj] at htri
        omega
      · rw [heq]
        omega
  obtain ⟨p, hp⟩ := (hconn.preconnected u v).exists_walk_length_eq_dist
  exact hp ▸ hwalk p

private lemma coord_dist_le {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (x s : Fin n → ℕ)
    (hstep : ∀ {u v}, G.Adj u v →
      Int.natAbs ((x u : ℤ) - (x v : ℤ)) + Int.natAbs ((s u : ℤ) - (s v : ℤ)) ≤ 1)
    (u v : Fin n) :
    Int.natAbs ((x u : ℤ) - (x v : ℤ)) + Int.natAbs ((s u : ℤ) - (s v : ℤ)) ≤ G.dist u v := by
  have hwalk : ∀ {a b : Fin n} (p : G.Walk a b),
      Int.natAbs ((x a : ℤ) - (x b : ℤ)) + Int.natAbs ((s a : ℤ) - (s b : ℤ)) ≤ p.length := by
    intro a b p
    induction p with
    | nil => simp
    | @cons a b c hab p' ih =>
      have h1 := hstep hab
      simp only [Walk.length_cons]
      omega
  obtain ⟨p, hp⟩ := (hconn.preconnected u v).exists_walk_length_eq_dist
  exact hp ▸ hwalk p

private lemma dist_le_sub_of_cycleGraph_le {n : ℕ} (hn : 3 ≤ n) {G : SimpleGraph (Fin n)}
    (hle : cycleGraph n ≤ G) {a b : Fin n} (hab : a.val ≤ b.val) :
    G.dist a b ≤ b.val - a.val := by
  have : NeZero n := ⟨by omega⟩
  have hconn : G.Connected := (connected_cycleGraph (by omega : 1 ≤ n)).mono hle
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b.val = a.val + d := ⟨b.val - a.val, by omega⟩
  have haux : ∀ (d : ℕ) (b : Fin n), b.val = a.val + d → G.dist a b ≤ d := by
    intro d
    induction d with
    | zero =>
      intro b hb
      have : b = a := Fin.ext (by omega)
      subst this
      simp
    | succ d ih =>
      intro b hb
      let b' : Fin n := ⟨a.val + d, by have := b.isLt; omega⟩
      have h1 := ih b' rfl
      have hadj : G.Adj b' b := by
        apply hle
        have hstep := TauCeti.cycleGraph_adj_add_one hn b'
        have heq : b' + 1 = b := by
          apply Fin.ext
          rw [Fin.val_add, fin_val_one (by omega : 1 < n)]
          dsimp only [b']
          rw [show a.val + d + 1 = b.val by omega, Nat.mod_eq_of_lt b.isLt]
        rwa [heq] at hstep
      have htri := hconn.dist_triangle (u := a) (v := b') (w := b)
      rw [G.dist_eq_one_iff_adj.mpr hadj] at htri
      omega
  have := haux d b hd
  omega

private lemma dist_le_sub_symm_of_cycleGraph_le {n : ℕ} (hn : 3 ≤ n) {G : SimpleGraph (Fin n)}
    (hle : cycleGraph n ≤ G) {a b : Fin n} (hba : b.val ≤ a.val) :
    G.dist a b ≤ a.val - b.val := by
  rw [G.dist_comm]
  exact dist_le_sub_of_cycleGraph_le hn hle hba

private lemma card_le_four_of_nested_chords {n S lo hi : ℕ} {H : SimpleGraph (Fin n)}
    (hNC : H.HasNoncrossingEdges) (hlo : lo ≤ hi) (hS_lo : 2 * hi < S) (hS_lt : S < n)
    (hchord : ∀ (i : ℕ), (h1 : lo ≤ i) → (h2 : i ≤ hi) →
      H.Adj ⟨i, by omega⟩ ⟨S - i, by omega⟩)
    (F : InteriorFace H)
    (hin : ∀ x ∈ F.1, lo ≤ x.val ∧ x.val ≤ S - lo)
    (hout : ∀ x ∈ F.1, x.val ≤ hi ∨ S - hi ≤ x.val) :
    F.1.card ≤ 4 := by
  let A : Finset ℕ := (Finset.Icc lo hi).filter fun i ↦ ∀ x ∈ F.1, i ≤ x.val ∧ x.val ≤ S - i
  have hloA : lo ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hlo⟩, hin⟩
  let i₀ : ℕ := A.max' ⟨lo, hloA⟩
  have hi₀_mem : i₀ ∈ A := Finset.max'_mem A ⟨lo, hloA⟩
  have hi₀_icc : lo ≤ i₀ ∧ i₀ ≤ hi := Finset.mem_Icc.mp (Finset.mem_filter.mp hi₀_mem).1
  have hi₀_in : ∀ x ∈ F.1, i₀ ≤ x.val ∧ x.val ≤ S - i₀ := (Finset.mem_filter.mp hi₀_mem).2
  by_cases htop : i₀ = hi
  · have hsub : F.1.image Fin.val ⊆ {hi, S - hi} := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      have h1 := hi₀_in x hx
      have h2 := hout x hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hcard : F.1.card = (F.1.image Fin.val).card :=
      (Finset.card_image_of_injective F.1 Fin.val_injective).symm
    have hle := Finset.card_le_card hsub
    have h2 : ({hi, S - hi} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    omega
  · have hi1_le : i₀ + 1 ≤ hi := by omega
    have hnotA : i₀ + 1 ∉ A := fun h ↦ by
      have := Finset.le_max' A (i₀ + 1) h
      omega
    have hnot_in : ¬ ∀ x ∈ F.1, i₀ + 1 ≤ x.val ∧ x.val ≤ S - (i₀ + 1) := by
      intro h
      exact hnotA (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hi1_le⟩, h⟩)
    have hlt_chord : (⟨i₀ + 1, by omega⟩ : Fin n) < ⟨S - (i₀ + 1), by omega⟩ :=
      Fin.lt_def.mpr (by dsimp; omega)
    have hadj_chord : H.Adj ⟨i₀ + 1, by omega⟩ ⟨S - (i₀ + 1), by omega⟩ :=
      hchord (i₀ + 1) (by omega) hi1_le
    have hsep := F.subset_left_or_right_of_edge hNC hlt_chord hadj_chord
    have hi1_out : ∀ x ∈ F.1, x.val ≤ i₀ + 1 ∨ S - (i₀ + 1) ≤ x.val := by
      rcases hsep with h1 | h2
      · exfalso
        exact hnot_in fun x hx ↦ by
          have ⟨ha, hb⟩ := h1 x hx
          rw [Fin.le_def] at ha hb
          exact ⟨ha, hb⟩
      · intro x hx
        rcases h2 x hx with ha | hb
        · left; exact Fin.le_def.mp ha
        · right; exact Fin.le_def.mp hb
    have hsub : F.1.image Fin.val ⊆ {i₀, i₀ + 1, S - (i₀ + 1), S - i₀} := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      have h1 := hi₀_in x hx
      have h2 := hi1_out x hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hcard : F.1.card = (F.1.image Fin.val).card :=
      (Finset.card_image_of_injective F.1 Fin.val_injective).symm
    have hle := Finset.card_le_card hsub
    have h4 : ({i₀, i₀ + 1, S - (i₀ + 1), S - i₀} : Finset ℕ).card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans ?_
      refine (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans ?_
      have : ({S - (i₀ + 1), S - i₀} : Finset ℕ).card ≤ 2 := Finset.card_le_two
      omega
    omega

private lemma sum_range_offFace_linear (r m : ℕ) :
    ∑ i ∈ Finset.range r, (4 * r + 2 * m - 4 * i) = 2 * m * r + 2 * r ^ 2 + 2 * r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ']
    have hcongr : ∑ i ∈ Finset.range r, (4 * (r + 1) + 2 * m - 4 * (i + 1)) =
        ∑ i ∈ Finset.range r, (4 * r + 2 * m - 4 * i) :=
      Finset.sum_congr rfl fun i _ ↦ by omega
    rw [hcongr, ih]
    have h0 : 4 * (r + 1) + 2 * m - 4 * 0 = 4 * r + 2 * m + 4 := by omega
    rw [h0]
    ring

private lemma sum_fin_offFace_linear (r m : ℕ) :
    ∑ i : Fin r, (4 * r + 2 * m - 4 * i.val) = 2 * m * r + 2 * r ^ 2 + 2 * r := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ 4 * r + 2 * m - 4 * i)]
  exact sum_range_offFace_linear r m

/-- Unified ladder-with-central-`q`-face graph on `Fin n` covering both `HnqEven`
(`S_right = n - 1`) and `HnqOdd` (`S_right = n - 2`). -/
private def hnqCore (r m n S_right : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧
      ((cycleGraph n).Adj u v ∨
        (u.val + v.val = n - 1 ∧ min u.val v.val ≤ r) ∨
        (u.val + v.val = S_right ∧ r + m - 1 ≤ min u.val v.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with hc | ⟨hs, hm⟩ | ⟨hs, hm⟩
    · exact Or.inl hc.symm
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma cycleGraph_le_hnqCore (r m n S_right : ℕ) :
    cycleGraph n ≤ hnqCore r m n S_right :=
  fun _ _ h ↦ ⟨h.ne, Or.inl h⟩

private lemma hasNoncrossingEdges_hnqCore {r m q n : ℕ} (hm : 2 ≤ m)
    (hq : q = 2 * m ∨ q = 2 * m + 1) (hn : n = 4 * r + q) :
    (hnqCore r m n (4 * r + 2 * m - 1)).HasNoncrossingEdges := by
  rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
  rw [Fin.lt_def] at hij hjk hkl
  have hl : l.val < n := l.isLt
  have hnc_ik : ¬ (cycleGraph n).Adj i k :=
    isChordlessInterval_cycleGraph n i k (by omega) (fun ⟨_, hkn⟩ ↦ by omega)
  have hnc_jl : ¬ (cycleGraph n).Adj j l :=
    isChordlessInterval_cycleGraph n j l (by omega) (fun ⟨hj0, _⟩ ↦ by omega)
  rcases hik.2 with hc | ⟨hs1, hm1⟩ | ⟨hs1, hm1⟩
  · exact hnc_ik hc
  · rcases hjl.2 with hc' | ⟨hs2, hm2⟩ | ⟨hs2, hm2⟩
    · exact hnc_jl hc'
    · omega
    · omega
  · rcases hjl.2 with hc' | ⟨hs2, hm2⟩ | ⟨hs2, hm2⟩
    · exact hnc_jl hc'
    · omega
    · omega

private lemma interiorFace_card_le_hnqCore {r m q n : ℕ} (hm : 2 ≤ m)
    (hq : q = 2 * m ∨ q = 2 * m + 1) (hn : n = 4 * r + q)
    (F : InteriorFace (hnqCore r m n (4 * r + 2 * m - 1))) :
    F.1.card ≤ q := by
  let H := hnqCore r m n (4 * r + 2 * m - 1)
  have hNC : H.HasNoncrossingEdges := hasNoncrossingEdges_hnqCore hm hq hn
  have hleft_chord : ∀ (i : ℕ), (hi : i ≤ r) →
      H.Adj ⟨i, by omega⟩ ⟨n - 1 - i, by omega⟩ := fun i hi ↦
    ⟨Fin.ne_of_val_ne (by dsimp; omega),
      Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)⟩
  have hright_chord : ∀ (i : ℕ), (hlo : r + m - 1 ≤ i) → (hhi : i ≤ 2 * r + m - 1) →
      H.Adj ⟨i, by omega⟩ ⟨4 * r + 2 * m - 1 - i, by omega⟩ := fun i hlo hhi ↦
    ⟨Fin.ne_of_val_ne (by dsimp; omega),
      Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)⟩
  have hsepL := F.subset_left_or_right_of_edge hNC
    (Fin.lt_def.mpr (by dsimp; omega) : (⟨r, by omega⟩ : Fin n) < ⟨n - 1 - r, by omega⟩)
    (hleft_chord r le_rfl)
  rcases hsepL with hL_in | hL_out
  · have hsepR := F.subset_left_or_right_of_edge hNC
      (Fin.lt_def.mpr (by dsimp; omega) :
        (⟨r + m - 1, by omega⟩ : Fin n) < ⟨3 * r + m, by omega⟩)
      (by simpa [show 4 * r + 2 * m - 1 - (r + m - 1) = 3 * r + m by omega] using
        hright_chord (r + m - 1) le_rfl (by omega))
    rcases hsepR with hR_in | hR_out
    · have h4 : F.1.card ≤ 4 :=
        card_le_four_of_nested_chords (S := 4 * r + 2 * m - 1) (lo := r + m - 1)
          (hi := 2 * r + m - 1) hNC (by omega) (by omega) (by omega)
          (fun i h1 h2 ↦ hright_chord i h1 h2) F
          (fun x hx ↦ by
            have ⟨ha, hb⟩ := hR_in x hx
            rw [Fin.le_def] at ha hb
            dsimp at ha hb
            omega)
          (fun x _ ↦ by omega)
      omega
    · have hsub : F.1.image Fin.val ⊆
          Finset.Icc r (r + m - 1) ∪ Finset.Icc (3 * r + m) (n - 1 - r) := by
        intro k hk
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
        have ⟨ha, hb⟩ := hL_in x hx
        rw [Fin.le_def] at ha hb
        dsimp at ha hb
        rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
        rcases hR_out x hx with hc | hd
        · left; rw [Fin.le_def] at hc; dsimp at hc; omega
        · right; rw [Fin.le_def] at hd; dsimp at hd; omega
      have hcard : F.1.card = (F.1.image Fin.val).card :=
        (Finset.card_image_of_injective F.1 Fin.val_injective).symm
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Nat.card_Icc, Nat.card_Icc] at hle
      omega
  · have h4 : F.1.card ≤ 4 :=
      card_le_four_of_nested_chords (S := n - 1) (lo := 0) (hi := r) hNC
        (Nat.zero_le r) (by omega) (by omega)
        (fun i _ h2 ↦ hleft_chord i h2) F
        (fun x _ ↦ ⟨Nat.zero_le _, by have := x.isLt; omega⟩)
        (fun x hx ↦ by
          rcases hL_out x hx with ha | hb
          · left; exact Fin.le_def.mp ha
          · right; exact Fin.le_def.mp hb)
    omega

private def hnqFaceVert {r m q n : ℕ} (hn : n = 4 * r + q) (t : Fin q) : Fin n :=
  if _ : t.val < m then ⟨r + t.val, by have := t.isLt; omega⟩
  else ⟨3 * r + t.val, by have := t.isLt; omega⟩

private lemma hnqFaceVert_val {r m q n : ℕ} (hn : n = 4 * r + q) (t : Fin q) :
    (hnqFaceVert (m := m) hn t).val = if t.val < m then r + t.val else 3 * r + t.val := by
  dsimp only [hnqFaceVert]
  split_ifs <;> rfl

private lemma sum_fin_split_face_offFace {r m q n : ℕ} (hm : 2 ≤ m)
    (hq : q = 2 * m ∨ q = 2 * m + 1) (hn : n = 4 * r + q) (f : Fin n → ℕ) :
    ∑ u : Fin n, f u =
      (∑ t : Fin q, f (hnqFaceVert (m := m) hn t)) +
      ∑ i : Fin r,
        (f ⟨i.val, by have := i.isLt; omega⟩ +
          f ⟨n - 1 - i.val, by have := i.isLt; omega⟩ +
          f ⟨2 * r + m - 1 - i.val, by have := i.isLt; omega⟩ +
          f ⟨2 * r + m + i.val, by have := i.isLt; omega⟩) := by
  let g : ℕ → ℕ := fun k ↦ if hk : k < n then f ⟨k, hk⟩ else 0
  have hg : ∀ k (hk : k < n), g k = f ⟨k, hk⟩ := fun k hk ↦ by simp [g, hk]
  have hLHS : ∑ u : Fin n, f u = ∑ k ∈ Finset.range n, g k := by
    rw [← Fin.sum_univ_eq_sum_range g]
    exact Finset.sum_congr rfl fun u _ ↦ (hg u.val u.isLt).symm
  have hsplit : ∑ k ∈ Finset.range n, g k =
      (∑ i ∈ Finset.range r, g i) +
      (∑ t ∈ Finset.range m, g (r + t)) +
      (∑ i ∈ Finset.range r, g (r + m + i)) +
      (∑ i ∈ Finset.range r, g (2 * r + m + i)) +
      (∑ t ∈ Finset.range (q - m), g (3 * r + m + t)) +
      (∑ i ∈ Finset.range r, g (3 * r + q + i)) := by
    have hn5 : n = (3 * r + q) + r := by omega
    have hn4 : 3 * r + q = (3 * r + m) + (q - m) := by omega
    have hn3 : 3 * r + m = (2 * r + m) + r := by omega
    have hn2 : 2 * r + m = (r + m) + r := by omega
    rw [hn5, Finset.sum_range_add, hn4, Finset.sum_range_add, hn3, Finset.sum_range_add,
      hn2, Finset.sum_range_add, Finset.sum_range_add]
  have hface : ∑ t : Fin q, f (hnqFaceVert (m := m) hn t) =
      (∑ t ∈ Finset.range m, g (r + t)) +
      (∑ t ∈ Finset.range (q - m), g (3 * r + m + t)) := by
    let gF : ℕ → ℕ := fun t ↦ if t < m then g (r + t) else g (3 * r + t)
    have h1 : ∑ t : Fin q, f (hnqFaceVert (m := m) hn t) = ∑ t ∈ Finset.range q, gF t := by
      rw [← Fin.sum_univ_eq_sum_range gF]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have ht := t.isLt
      dsimp only [gF, hnqFaceVert]
      split_ifs with htm
      · exact (hg (r + t.val) (by omega)).symm
      · exact (hg (3 * r + t.val) (by omega)).symm
    have hq_split : ∑ t ∈ Finset.range q, gF t =
        (∑ t ∈ Finset.range m, gF t) + ∑ t ∈ Finset.range (q - m), gF (m + t) := by
      rw [← Finset.sum_range_add, show m + (q - m) = q by omega]
    rw [h1, hq_split]
    congr 1
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htm : t < m := Finset.mem_range.mp ht
      simp [gF, htm]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      have htm : ¬ m + t < m := by omega
      simp only [gF, htm, ↓reduceIte]
      congr 1; omega
  have hrefl2 : ∑ i ∈ Finset.range r, g (3 * r + q + i) =
      ∑ i ∈ Finset.range r, g (n - 1 - i) := by
    rw [← Finset.sum_range_reflect (fun i ↦ g (3 * r + q + i)) r]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    congr 1; omega
  have hrefl3 : ∑ i ∈ Finset.range r, g (r + m + i) =
      ∑ i ∈ Finset.range r, g (2 * r + m - 1 - i) := by
    rw [← Finset.sum_range_reflect (fun i ↦ g (r + m + i)) r]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    congr 1; omega
  have hoff : ∑ i : Fin r,
        (f ⟨i.val, by have := i.isLt; omega⟩ +
          f ⟨n - 1 - i.val, by have := i.isLt; omega⟩ +
          f ⟨2 * r + m - 1 - i.val, by have := i.isLt; omega⟩ +
          f ⟨2 * r + m + i.val, by have := i.isLt; omega⟩) =
      (∑ i ∈ Finset.range r, g i) + (∑ i ∈ Finset.range r, g (n - 1 - i)) +
      (∑ i ∈ Finset.range r, g (2 * r + m - 1 - i)) +
      (∑ i ∈ Finset.range r, g (2 * r + m + i)) := by
    rw [← Fin.sum_univ_eq_sum_range g, ← Fin.sum_univ_eq_sum_range (fun i ↦ g (n - 1 - i)),
      ← Fin.sum_univ_eq_sum_range (fun i ↦ g (2 * r + m - 1 - i)),
      ← Fin.sum_univ_eq_sum_range (fun i ↦ g (2 * r + m + i))]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := i.isLt
    rw [hg i.val (by omega), hg (n - 1 - i.val) (by omega),
      hg (2 * r + m - 1 - i.val) (by omega), hg (2 * r + m + i.val) (by omega)]
  rw [hLHS, hsplit, hface, hrefl2, hrefl3, hoff]
  ring

private def hnqPi {r m q n : ℕ} (hm : 2 ≤ m) (hq : q = 2 * m ∨ q = 2 * m + 1)
    (u : Fin n) : Fin q :=
  if h1 : u.val < r then ⟨0, by omega⟩
  else if h2 : u.val < r + m then ⟨u.val - r, by omega⟩
  else if h3 : u.val < 2 * r + m then ⟨m - 1, by omega⟩
  else if h4 : u.val < 3 * r + m then ⟨m, by omega⟩
  else if h5 : u.val < 3 * r + q then ⟨u.val - 3 * r, by omega⟩
  else ⟨q - 1, by omega⟩

private lemma hnqPi_val {r m q n : ℕ} (hm : 2 ≤ m) (hq : q = 2 * m ∨ q = 2 * m + 1)
    (u : Fin n) :
    (hnqPi (r := r) hm hq u).val =
      if u.val < r then 0
      else if u.val < r + m then u.val - r
      else if u.val < 2 * r + m then m - 1
      else if u.val < 3 * r + m then m
      else if u.val < 3 * r + q then u.val - 3 * r
      else q - 1 := by
  dsimp only [hnqPi]
  split_ifs <;> rfl

private lemma cycleGraph_adj_of_val_cases {q : ℕ} (hq : 3 ≤ q) {a b : Fin q}
    (h : b.val = a.val + 1 ∨ a.val = b.val + 1 ∨
      (a.val = 0 ∧ b.val = q - 1) ∨ (a.val = q - 1 ∧ b.val = 0)) :
    (cycleGraph q).Adj a b := by
  have : NeZero q := ⟨by omega⟩
  have hval1q : (1 : Fin q).val = 1 := fin_val_one (by omega)
  have hsucc : ∀ (x y : Fin q), y.val = x.val + 1 → (cycleGraph q).Adj x y := by
    intro x y hxy
    have h1 := TauCeti.cycleGraph_adj_add_one hq x
    have heq : x + 1 = y := by
      apply Fin.ext; rw [Fin.val_add, hval1q, ← hxy, Nat.mod_eq_of_lt y.isLt]
    rwa [heq] at h1
  have hwrap : ∀ (x y : Fin q), x.val = q - 1 → y.val = 0 → (cycleGraph q).Adj x y := by
    intro x y hx hy
    have h1 := TauCeti.cycleGraph_adj_add_one hq x
    have heq : x + 1 = y := by
      apply Fin.ext
      rw [Fin.val_add, hval1q, hx, hy, show q - 1 + 1 = q by omega, Nat.mod_self]
    rwa [heq] at h1
  rcases h with h1 | h2 | ⟨h3, h4⟩ | ⟨h5, h6⟩
  · exact hsucc a b h1
  · exact (hsucc b a h2).symm
  · exact (hwrap b a h4 h3).symm
  · exact hwrap a b h5 h6

private lemma hnqPi_adj_of_succ {r m q n : ℕ} (hm : 2 ≤ m) (hq : q = 2 * m ∨ q = 2 * m + 1)
    {u v : Fin n} (huv : v.val = u.val + 1) :
    (cycleGraph q).Adj (hnqPi (r := r) hm hq u) (hnqPi (r := r) hm hq v) ∨
      hnqPi (r := r) hm hq u = hnqPi (r := r) hm hq v := by
  have hval_diff : (hnqPi (r := r) hm hq v).val = (hnqPi (r := r) hm hq u).val ∨
      (hnqPi (r := r) hm hq v).val = (hnqPi (r := r) hm hq u).val + 1 := by
    rw [hnqPi_val, hnqPi_val, huv]
    by_cases h1 : u.val + 1 < r
    · left; simp [h1, show u.val < r by omega]
    · by_cases h2 : u.val < r
      · left; have : u.val + 1 < r + m := by omega
        simp [h1, h2, this]
      · by_cases h3 : u.val + 1 < r + m
        · right; have : u.val < r + m := by omega
          simp [h1, h2, h3, this]; omega
        · by_cases h4 : u.val < r + m
          · by_cases h4' : u.val + 1 < 2 * r + m
            · left; simp [h1, h2, h3, h4, h4']; omega
            · right; have : u.val + 1 < 3 * r + m ∨ u.val + 1 < 3 * r + q := by omega
              simp only [h1, h2, h3, h4, h4', ↓reduceIte]
              split_ifs <;> omega
          · by_cases h5 : u.val + 1 < 2 * r + m
            · left; have : u.val < 2 * r + m := by omega
              simp [h1, h2, h3, h4, h5, this]
            · by_cases h6 : u.val < 2 * r + m
              · right; have : u.val + 1 < 3 * r + m := by omega
                simp [h1, h2, h3, h4, h5, h6, this]; omega
              · by_cases h7 : u.val + 1 < 3 * r + m
                · left; have : u.val < 3 * r + m := by omega
                  simp [h1, h2, h3, h4, h5, h6, h7, this]
                · by_cases h8 : u.val < 3 * r + m
                  · left; have : u.val + 1 < 3 * r + q := by omega
                    simp [h1, h2, h3, h4, h5, h6, h7, h8, this]; omega
                  · by_cases h9 : u.val + 1 < 3 * r + q
                    · right; have : u.val < 3 * r + q := by omega
                      simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, this]; omega
                    · by_cases h10 : u.val < 3 * r + q
                      · left; simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]; omega
                      · left; simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  rcases hval_diff with heq | hstep
  · exact Or.inr (Fin.ext heq.symm)
  · exact Or.inl (cycleGraph_adj_of_val_cases (by omega) (Or.inl hstep))

private lemma hnqPi_adj {r m q n : ℕ} (hm : 2 ≤ m) (hq : q = 2 * m ∨ q = 2 * m + 1)
    (hn : n = 4 * r + q) {u v : Fin n}
    (hadj : (hnqCore r m n (4 * r + 2 * m - 1)).Adj u v) :
    (cycleGraph q).Adj (hnqPi (r := r) hm hq u) (hnqPi (r := r) hm hq v) ∨
      hnqPi (r := r) hm hq u = hnqPi (r := r) hm hq v := by
  have : NeZero n := ⟨by omega⟩
  have hval1n : (1 : Fin n).val = 1 := fin_val_one (by omega)
  have h0_val : ∀ x : Fin n, x.val ≤ r → (hnqPi (r := r) hm hq x).val = 0 := fun x hx ↦ by
    rw [hnqPi_val]; split_ifs <;> omega
  have hq1_val : ∀ x : Fin n, 3 * r + q - 1 ≤ x.val → (hnqPi (r := r) hm hq x).val = q - 1 :=
    fun x hx ↦ by rw [hnqPi_val]; split_ifs <;> omega
  have hm1_val : ∀ x : Fin n, r + m - 1 ≤ x.val → x.val < 2 * r + m →
      (hnqPi (r := r) hm hq x).val = m - 1 := fun x h1 h2 ↦ by rw [hnqPi_val]; split_ifs <;> omega
  have hm_val : ∀ x : Fin n, 2 * r + m ≤ x.val → x.val ≤ 3 * r + m →
      (hnqPi (r := r) hm hq x).val = m := fun x h1 h2 ↦ by rw [hnqPi_val]; split_ifs <;> omega
  rcases hadj.2 with hc | ⟨hs, hmin⟩ | ⟨hs, hmin⟩
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hc with heq | heq
    · have hval := congrArg Fin.val heq
      rw [Fin.val_add, hval1n] at hval
      by_cases hlt : u.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hval
        exact hnqPi_adj_of_succ hm hq hval
      · have hu_last : u.val = n - 1 := by have := u.isLt; omega
        rw [show u.val + 1 = n by omega, Nat.mod_self] at hval
        exact Or.inl (cycleGraph_adj_of_val_cases (by omega)
          (Or.inr (Or.inr (Or.inr ⟨hq1_val u (by omega), h0_val v (by omega)⟩))))
    · have hval := congrArg Fin.val heq
      rw [Fin.val_add, hval1n] at hval
      by_cases hlt : v.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hval
        rcases hnqPi_adj_of_succ hm hq hval with h1 | h2
        · exact Or.inl h1.symm
        · exact Or.inr h2.symm
      · have hv_last : v.val = n - 1 := by have := v.isLt; omega
        rw [show v.val + 1 = n by omega, Nat.mod_self] at hval
        exact Or.inl (cycleGraph_adj_of_val_cases (by omega)
          (Or.inr (Or.inr (Or.inl ⟨h0_val u (by omega), hq1_val v (by omega)⟩))))
  · rcases le_or_gt u.val v.val with huv | huv
    · exact Or.inl (cycleGraph_adj_of_val_cases (by omega)
        (Or.inr (Or.inr (Or.inl ⟨h0_val u (by omega), hq1_val v (by omega)⟩))))
    · exact Or.inl (cycleGraph_adj_of_val_cases (by omega)
        (Or.inr (Or.inr (Or.inr ⟨hq1_val u (by omega), h0_val v (by omega)⟩))))
  · have hne : u.val ≠ v.val := fun h ↦ hadj.1 (Fin.ext h)
    rcases lt_or_gt_of_ne hne with huv | huv
    · exact Or.inl (cycleGraph_adj_of_val_cases (by omega)
        (Or.inl (by rw [hm1_val u (by omega) (by omega), hm_val v (by omega) (by omega)]; omega)))
    · exact Or.inl (cycleGraph_adj_of_val_cases (by omega)
        (Or.inr (Or.inl
          (by rw [hm_val u (by omega) (by omega), hm1_val v (by omega) (by omega)]; omega))))

private def hnqX (r m n : ℕ) (u : Fin n) : ℕ :=
  if u.val < 2 * r + m then u.val
  else if u.val ≤ 3 * r + m then 4 * r + 2 * m - 1 - u.val
  else n - 1 - u.val

private def hnqS (r m n : ℕ) (u : Fin n) : ℕ :=
  if u.val < 2 * r + m then 0 else 1

private lemma hnqCoord_step_succ {r m q n : ℕ} (hm : 2 ≤ m)
    (hq : q = 2 * m ∨ q = 2 * m + 1) (hn : n = 4 * r + q)
    {u v : Fin n} (huv : v.val = u.val + 1) :
    Int.natAbs ((hnqX r m n u : ℤ) - (hnqX r m n v : ℤ)) +
      Int.natAbs ((hnqS r m n u : ℤ) - (hnqS r m n v : ℤ)) ≤ 1 := by
  have hv := v.isLt
  dsimp only [hnqX, hnqS]
  rw [huv]
  by_cases h1 : u.val + 1 < 2 * r + m
  · have h1' : u.val < 2 * r + m := by omega
    simp only [h1, h1', ↓reduceIte]; omega
  · by_cases h2 : u.val < 2 * r + m
    · have h3 : u.val + 1 ≤ 3 * r + m := by omega
      simp only [h1, h2, h3, ↓reduceIte]; omega
    · by_cases h3 : u.val + 1 ≤ 3 * r + m
      · have h3' : u.val ≤ 3 * r + m := by omega
        simp only [h1, h2, h3, h3', ↓reduceIte]; omega
      · by_cases h4 : u.val ≤ 3 * r + m
        · simp only [h1, h2, h3, h4, ↓reduceIte]; omega
        · simp only [h1, h2, h3, h4, ↓reduceIte]; omega

private lemma hnqCoord_step {r m q n : ℕ} (hm : 2 ≤ m)
    (hq : q = 2 * m ∨ q = 2 * m + 1) (hn : n = 4 * r + q)
    {u v : Fin n} (hadj : (hnqCore r m n (4 * r + 2 * m - 1)).Adj u v) :
    Int.natAbs ((hnqX r m n u : ℤ) - (hnqX r m n v : ℤ)) +
      Int.natAbs ((hnqS r m n u : ℤ) - (hnqS r m n v : ℤ)) ≤ 1 := by
  have : NeZero n := ⟨by omega⟩
  have hval1n : (1 : Fin n).val = 1 := fin_val_one (by omega)
  have hu := u.isLt; have hv := v.isLt
  have hne : u.val ≠ v.val := fun h ↦ hadj.1 (Fin.ext h)
  have hsymm : ∀ a b : Fin n,
      Int.natAbs ((hnqX r m n b : ℤ) - (hnqX r m n a : ℤ)) +
        Int.natAbs ((hnqS r m n b : ℤ) - (hnqS r m n a : ℤ)) =
      Int.natAbs ((hnqX r m n a : ℤ) - (hnqX r m n b : ℤ)) +
        Int.natAbs ((hnqS r m n a : ℤ) - (hnqS r m n b : ℤ)) := fun a b ↦ by omega
  rcases hadj.2 with hc | ⟨hs, hmin⟩ | ⟨hs, hmin⟩
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hc with heq | heq
    · have hval := congrArg Fin.val heq
      rw [Fin.val_add, hval1n] at hval
      by_cases hlt : u.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hval
        exact hnqCoord_step_succ hm hq hn hval
      · rw [show u.val + 1 = n by omega, Nat.mod_self] at hval
        dsimp only [hnqX, hnqS]
        have hu1 : ¬ u.val < 2 * r + m := by omega
        have hu2 : ¬ u.val ≤ 3 * r + m := by omega
        have hv1 : v.val < 2 * r + m := by omega
        simp only [hu1, hu2, hv1, ↓reduceIte]; omega
    · have hval := congrArg Fin.val heq
      rw [Fin.val_add, hval1n] at hval
      by_cases hlt : v.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hval
        rw [← hsymm u v]
        exact hnqCoord_step_succ hm hq hn hval
      · rw [show v.val + 1 = n by omega, Nat.mod_self] at hval
        dsimp only [hnqX, hnqS]
        have hv1 : ¬ v.val < 2 * r + m := by omega
        have hv2 : ¬ v.val ≤ 3 * r + m := by omega
        have hu1 : u.val < 2 * r + m := by omega
        simp only [hv1, hv2, hu1, ↓reduceIte]; omega
  · dsimp only [hnqX, hnqS]
    rcases lt_or_gt_of_ne hne with huv | huv
    · have hu1 : u.val < 2 * r + m := by omega
      have hv1 : ¬ v.val < 2 * r + m := by omega
      have hv2 : ¬ v.val ≤ 3 * r + m := by omega
      simp only [hu1, hv1, hv2, ↓reduceIte]; omega
    · have hv1 : v.val < 2 * r + m := by omega
      have hu1 : ¬ u.val < 2 * r + m := by omega
      have hu2 : ¬ u.val ≤ 3 * r + m := by omega
      simp only [hv1, hu1, hu2, ↓reduceIte]; omega
  · dsimp only [hnqX, hnqS]
    rcases lt_or_gt_of_ne hne with huv | huv
    · have hu1 : u.val < 2 * r + m := by omega
      have hv1 : ¬ v.val < 2 * r + m := by omega
      have hv2 : v.val ≤ 3 * r + m := by omega
      simp only [hu1, hv1, hv2, ↓reduceIte]; omega
    · have hv1 : v.val < 2 * r + m := by omega
      have hu1 : ¬ u.val < 2 * r + m := by omega
      have hu2 : u.val ≤ 3 * r + m := by omega
      simp only [hv1, hu1, hu2, ↓reduceIte]; omega

private lemma distWeight_cycleGraph_sq_div {q m : ℕ} (hm : 2 ≤ m)
    (hq : q = 2 * m ∨ q = 2 * m + 1) (v : Fin q) :
    (cycleGraph q).distWeight v = q ^ 2 / 4 := by
  rw [distWeight_cycleGraph (by omega : 2 ≤ q) v]
  rcases hq with rfl | rfl
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨m, by omega⟩ h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩)]
    have : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    omega

private lemma distWeight_hnqCore_ge {r m q n : ℕ} (hm : 2 ≤ m)
    (hq : q = 2 * m ∨ q = 2 * m + 1) (hn : n = 4 * r + q) (v : Fin n) :
    q ^ 2 / 4 + 2 * m * r + 2 * r ^ 2 + 2 * r ≤
      (hnqCore r m n (4 * r + 2 * m - 1)).distWeight v := by
  let H := hnqCore r m n (4 * r + 2 * m - 1)
  have hcyc : cycleGraph n ≤ H := cycleGraph_le_hnqCore r m n (4 * r + 2 * m - 1)
  have hconn : H.Connected := (connected_cycleGraph (by omega : 1 ≤ n)).mono hcyc
  rw [H.distWeight_def, sum_fin_split_face_offFace hm hq hn]
  have hface_lb : q ^ 2 / 4 ≤ ∑ t : Fin q, H.dist v (hnqFaceVert (m := m) hn t) := by
    have hπ_face : ∀ t : Fin q, hnqPi (r := r) hm hq (hnqFaceVert (m := m) hn t) = t := by
      intro t
      apply Fin.ext
      rw [hnqPi_val, hnqFaceVert_val]
      have ht := t.isLt
      by_cases htm : t.val < m
      · simp only [htm, ↓reduceIte]
        have h1 : ¬ r + t.val < r := by omega
        have h2 : r + t.val < r + m := by omega
        simp only [h1, h2, ↓reduceIte]; omega
      · simp only [htm, ↓reduceIte]
        have h1 : ¬ 3 * r + t.val < r := by omega
        have h2 : ¬ 3 * r + t.val < r + m := by omega
        have h3 : ¬ 3 * r + t.val < 2 * r + m := by omega
        have h4 : ¬ 3 * r + t.val < 3 * r + m := by omega
        have h5 : 3 * r + t.val < 3 * r + q := by omega
        simp only [h1, h2, h3, h4, h5, ↓reduceIte]; omega
    rw [← distWeight_cycleGraph_sq_div hm hq (hnqPi (r := r) hm hq v),
      (cycleGraph q).distWeight_def]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have h1 := cycleGraph_dist_le_of_contraction (by omega : 3 ≤ q) hconn
      (hnqPi (r := r) hm hq) (hnqPi_adj hm hq hn) v (hnqFaceVert (m := m) hn t)
    rwa [hπ_face t] at h1
  have hoff_lb : 2 * m * r + 2 * r ^ 2 + 2 * r ≤
      ∑ i : Fin r,
        (H.dist v ⟨i.val, by have := i.isLt; omega⟩ +
          H.dist v ⟨n - 1 - i.val, by have := i.isLt; omega⟩ +
          H.dist v ⟨2 * r + m - 1 - i.val, by have := i.isLt; omega⟩ +
          H.dist v ⟨2 * r + m + i.val, by have := i.isLt; omega⟩) := by
    rw [← sum_fin_offFace_linear r m]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := i.isLt
    have h1 := coord_dist_le hconn (hnqX r m n) (hnqS r m n) (hnqCoord_step hm hq hn)
      v ⟨i.val, by omega⟩
    have h2 := coord_dist_le hconn (hnqX r m n) (hnqS r m n) (hnqCoord_step hm hq hn)
      v ⟨n - 1 - i.val, by omega⟩
    have h3 := coord_dist_le hconn (hnqX r m n) (hnqS r m n) (hnqCoord_step hm hq hn)
      v ⟨2 * r + m - 1 - i.val, by omega⟩
    have h4 := coord_dist_le hconn (hnqX r m n) (hnqS r m n) (hnqCoord_step hm hq hn)
      v ⟨2 * r + m + i.val, by omega⟩
    have hlt1 : i.val < 2 * r + m := by omega
    have hlt2a : ¬ n - 1 - i.val < 2 * r + m := by omega
    have hlt2b : ¬ n - 1 - i.val ≤ 3 * r + m := by omega
    have hlt3 : 2 * r + m - 1 - i.val < 2 * r + m := by omega
    have hlt4a : ¬ 2 * r + m + i.val < 2 * r + m := by omega
    have hlt4b : 2 * r + m + i.val ≤ 3 * r + m := by omega
    have hx1 : hnqX r m n ⟨i.val, by omega⟩ = i.val := by
      dsimp only [hnqX]; simp only [hlt1, ↓reduceIte]
    have hs1 : hnqS r m n ⟨i.val, by omega⟩ = 0 := by
      dsimp only [hnqS]; simp only [hlt1, ↓reduceIte]
    have hx2 : hnqX r m n ⟨n - 1 - i.val, by omega⟩ = i.val := by
      dsimp only [hnqX]; simp only [hlt2a, hlt2b, ↓reduceIte]; omega
    have hs2 : hnqS r m n ⟨n - 1 - i.val, by omega⟩ = 1 := by
      dsimp only [hnqS]; simp only [hlt2a, ↓reduceIte]
    have hx3 : hnqX r m n ⟨2 * r + m - 1 - i.val, by omega⟩ = 2 * r + m - 1 - i.val := by
      dsimp only [hnqX]; simp only [hlt3, ↓reduceIte]
    have hs3 : hnqS r m n ⟨2 * r + m - 1 - i.val, by omega⟩ = 0 := by
      dsimp only [hnqS]; simp only [hlt3, ↓reduceIte]
    have hx4 : hnqX r m n ⟨2 * r + m + i.val, by omega⟩ = 2 * r + m - 1 - i.val := by
      dsimp only [hnqX]; simp only [hlt4a, hlt4b, ↓reduceIte]; omega
    have hs4 : hnqS r m n ⟨2 * r + m + i.val, by omega⟩ = 1 := by
      dsimp only [hnqS]; simp only [hlt4a, ↓reduceIte]
    have hsv : hnqS r m n v = 0 ∨ hnqS r m n v = 1 := by
      dsimp only [hnqS]; split_ifs <;> simp
    rw [hx1, hs1] at h1; rw [hx2, hs2] at h2; rw [hx3, hs3] at h3; rw [hx4, hs4] at h4
    rcases hsv with hs0 | hs1' <;> omega
  omega

private lemma distWeight_hnqCore_ar_le {r m q n : ℕ} (hm : 2 ≤ m)
    (hq : q = 2 * m ∨ q = 2 * m + 1) (hn : n = 4 * r + q) :
    (hnqCore r m n (4 * r + 2 * m - 1)).distWeight ⟨r, by omega⟩ ≤
      q ^ 2 / 4 + 2 * m * r + 2 * r ^ 2 + 2 * r := by
  let H := hnqCore r m n (4 * r + 2 * m - 1)
  have hcyc : cycleGraph n ≤ H := cycleGraph_le_hnqCore r m n (4 * r + 2 * m - 1)
  have hconn : H.Connected := (connected_cycleGraph (by omega : 1 ≤ n)).mono hcyc
  have : NeZero q := ⟨by omega⟩
  let ar : Fin n := ⟨r, by omega⟩
  have har : ar.val = r := rfl
  change H.distWeight ar ≤ _
  rw [H.distWeight_def, sum_fin_split_face_offFace hm hq hn]
  have hface_ub : ∑ t : Fin q, H.dist ar (hnqFaceVert (m := m) hn t) ≤ q ^ 2 / 4 := by
    rw [← distWeight_cycleGraph_sq_div hm hq ⟨0, by omega⟩, (cycleGraph q).distWeight_def]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hdist_cyc : (cycleGraph q).dist ⟨0, by omega⟩ t = min t.val (q - t.val) := by
      rw [dist_cycleGraph, cycleDist_def]
      change min (t - 0).val (0 - t).val = min t.val (q - t.val)
      rw [sub_zero, zero_sub, Fin.val_neg]
      split_ifs with ht0
      · subst ht0; simp
      · rfl
    rw [hdist_cyc]
    have ht := t.isLt
    let u : Fin n := hnqFaceVert (m := m) hn t
    change H.dist ar u ≤ min t.val (q - t.val)
    by_cases htm : t.val < m
    · have hu_val : u.val = r + t.val := by
        rw [hnqFaceVert_val, ite_eq_left_iff.mpr fun h ↦ absurd htm h]
      have h1 : H.dist ar u ≤ u.val - ar.val :=
        dist_le_sub_of_cycleGraph_le (by omega : 3 ≤ n) hcyc (by omega)
      omega
    · have hu_val : u.val = 3 * r + t.val := by
        rw [hnqFaceVert_val, ite_eq_right_iff.mpr fun h ↦ absurd h htm]
      have hleft_ub : H.dist ar u ≤ q - t.val := by
        let br : Fin n := ⟨n - 1 - r, by omega⟩
        have hbr : br.val = n - 1 - r := rfl
        have hadj_r : H.Adj ar br :=
          ⟨Fin.ne_of_val_ne (by omega),
            Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
        have htri := hconn.dist_triangle (u := ar) (v := br) (w := u)
        rw [H.dist_eq_one_iff_adj.mpr hadj_r] at htri
        have hstep : H.dist br u ≤ br.val - u.val :=
          dist_le_sub_symm_of_cycleGraph_le (by omega : 3 ≤ n) hcyc (by omega)
        omega
      have hright_ub : H.dist ar u ≤ t.val := by
        let am : Fin n := ⟨r + m - 1, by omega⟩
        let bm : Fin n := ⟨3 * r + m, by omega⟩
        have ham : am.val = r + m - 1 := rfl
        have hbm : bm.val = 3 * r + m := rfl
        have hadj_m : H.Adj am bm :=
          ⟨Fin.ne_of_val_ne (by omega),
            Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
        have htri1 := hconn.dist_triangle (u := ar) (v := am) (w := u)
        have htri2 := hconn.dist_triangle (u := am) (v := bm) (w := u)
        rw [H.dist_eq_one_iff_adj.mpr hadj_m] at htri2
        have hs1 : H.dist ar am ≤ am.val - ar.val :=
          dist_le_sub_of_cycleGraph_le (by omega : 3 ≤ n) hcyc (by omega)
        have hs2 : H.dist bm u ≤ u.val - bm.val :=
          dist_le_sub_of_cycleGraph_le (by omega : 3 ≤ n) hcyc (by omega)
        omega
      exact le_min hright_ub hleft_ub
  have hoff_ub :
      ∑ i : Fin r,
        (H.dist ar ⟨i.val, by have := i.isLt; omega⟩ +
          H.dist ar ⟨n - 1 - i.val, by have := i.isLt; omega⟩ +
          H.dist ar ⟨2 * r + m - 1 - i.val, by have := i.isLt; omega⟩ +
          H.dist ar ⟨2 * r + m + i.val, by have := i.isLt; omega⟩) ≤
      2 * m * r + 2 * r ^ 2 + 2 * r := by
    rw [← sum_fin_offFace_linear r m]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := i.isLt
    let u1 : Fin n := ⟨i.val, by omega⟩
    let u2 : Fin n := ⟨n - 1 - i.val, by omega⟩
    let u3 : Fin n := ⟨2 * r + m - 1 - i.val, by omega⟩
    let u4 : Fin n := ⟨2 * r + m + i.val, by omega⟩
    have hu1 : u1.val = i.val := rfl
    have hu2 : u2.val = n - 1 - i.val := rfl
    have hu3 : u3.val = 2 * r + m - 1 - i.val := rfl
    have hu4 : u4.val = 2 * r + m + i.val := rfl
    change H.dist ar u1 + H.dist ar u2 + H.dist ar u3 + H.dist ar u4 ≤ _
    have hd1 : H.dist ar u1 ≤ ar.val - u1.val :=
      dist_le_sub_symm_of_cycleGraph_le (by omega : 3 ≤ n) hcyc (by omega)
    have hadj12 : H.Adj u1 u2 :=
      ⟨Fin.ne_of_val_ne (by omega), Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
    have hd2 : H.dist ar u2 ≤ r - i.val + 1 := by
      have htri := hconn.dist_triangle (u := ar) (v := u1) (w := u2)
      rw [H.dist_eq_one_iff_adj.mpr hadj12] at htri
      omega
    have hd3 : H.dist ar u3 ≤ u3.val - ar.val :=
      dist_le_sub_of_cycleGraph_le (by omega : 3 ≤ n) hcyc (by omega)
    have hadj34 : H.Adj u3 u4 :=
      ⟨Fin.ne_of_val_ne (by omega), Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
    have hd4 : H.dist ar u4 ≤ r + m - i.val := by
      have htri := hconn.dist_triangle (u := ar) (v := u3) (w := u4)
      rw [H.dist_eq_one_iff_adj.mpr hadj34] at htri
      omega
    omega
  omega

private lemma graphWeight_hnqCore {r m q n : ℕ} (hm : 2 ≤ m)
    (hq : q = 2 * m ∨ q = 2 * m + 1) (hn : n = 4 * r + q) :
    (hnqCore r m n (4 * r + 2 * m - 1)).graphWeight =
      q ^ 2 / 4 + 2 * m * r + 2 * r ^ 2 + 2 * r := by
  let H := hnqCore r m n (4 * r + 2 * m - 1)
  refine le_antisymm
    ((H.graphWeight_le_distWeight ⟨r, by omega⟩).trans (distWeight_hnqCore_ar_le hm hq hn)) ?_
  have : Nonempty (Fin n) := ⟨⟨r, by omega⟩⟩
  obtain ⟨v, hv⟩ := H.exists_distWeight_eq_graphWeight
  exact hv ▸ distWeight_hnqCore_ge hm hq hn v

end SharedCore

/-! ### Example 3.1 (Part 1): Even Maximum Face Length `q ≥ 4` -/

section EvenExample

/-- The $2$-connected outerplanar graph $H_{n,q}$ for even $q \ge 4$ (Example 3.1), labeled in
cyclic order along its outer Hamiltonian cycle: $a_i \mapsto i$ and $b_i \mapsto n - 1 - i$ for
$0 \le i < n / 2$, with vertical chords $a_i b_i$ for $i \le (n - q) / 4$ and
$(n + q) / 4 - 1 \le i < n / 2$. -/
@[expose] def HnqEven (q n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧
      ((cycleGraph n).Adj u v ∨
        (u.val + v.val = n - 1 ∧
          (min u.val v.val ≤ (n - q) / 4 ∨ (n + q) / 4 - 1 ≤ min u.val v.val)))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with hc | ⟨hs, hm⟩
    · exact Or.inl hc.symm
    · exact Or.inr ⟨by omega, by omega⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma HnqEven_adj {q n : ℕ} {u v : Fin n} :
    (HnqEven q n).Adj u v ↔
      u ≠ v ∧
        ((cycleGraph n).Adj u v ∨
          (u.val + v.val = n - 1 ∧
            (min u.val v.val ≤ (n - q) / 4 ∨ (n + q) / 4 - 1 ≤ min u.val v.val))) :=
  Iff.rfl

private lemma HnqEven_eq_hnqCore {q n r m : ℕ} (hm : 2 ≤ m) (hq : q = 2 * m)
    (hn : n = 4 * r + q) :
    HnqEven q n = hnqCore r m n (4 * r + 2 * m - 1) := by
  ext u v
  simp only [HnqEven, hnqCore]
  have h1 : (n - q) / 4 = r := by omega
  have h2 : (n + q) / 4 - 1 = r + m - 1 := by omega
  have h3 : 4 * r + 2 * m - 1 = n - 1 := by omega
  rw [h1, h2, h3]
  tauto

/-- `HnqEven q n` has non-crossing edges in the canonical cyclic order on `Fin n`. -/
theorem hasNoncrossingEdges_HnqEven {q n : ℕ} (hq : 4 ≤ q) (hqe : Even q)
    (hnq : q ≤ n) (hdvd : 4 ∣ n - q) :
    (HnqEven q n).HasNoncrossingEdges := by
  obtain ⟨m, rfl⟩ := hqe
  obtain ⟨r, hr⟩ := hdvd
  rw [HnqEven_eq_hnqCore (r := r) (m := m) (by omega) (by omega) (by omega)]
  exact hasNoncrossingEdges_hnqCore (q := m + m) (by omega) (Or.inl (by omega)) (by omega)

/-- `HnqEven q n` is outerplanar. -/
theorem isOuterplanar_HnqEven {q n : ℕ} (hq : 4 ≤ q) (hqe : Even q)
    (hnq : q ≤ n) (hdvd : 4 ∣ n - q) :
    (HnqEven q n).IsOuterplanar :=
  (hasNoncrossingEdges_HnqEven hq hqe hnq hdvd).isOuterplanar

/-- `HnqEven q n` is `2`-vertex-connected. -/
theorem isVertexConnected_HnqEven {q n : ℕ} (hq : 4 ≤ q) (hqe : Even q)
    (hnq : q ≤ n) (hdvd : 4 ∣ n - q) :
    (HnqEven q n).IsVertexConnected 2 := by
  obtain ⟨m, rfl⟩ := hqe
  obtain ⟨r, hr⟩ := hdvd
  rw [HnqEven_eq_hnqCore (r := r) (m := m) (by omega) (by omega) (by omega)]
  exact isVertexConnected_two_of_cycleGraph_le (by omega) (cycleGraph_le_hnqCore _ _ _ _)

/-- Every interior face of `HnqEven q n` has length at most `q`. -/
theorem interiorFace_card_le_HnqEven {q n : ℕ} (hq : 4 ≤ q) (hqe : Even q)
    (hnq : q ≤ n) (hdvd : 4 ∣ n - q) :
    ∀ F : InteriorFace (HnqEven q n), F.1.card ≤ q := by
  obtain ⟨m, rfl⟩ := hqe
  obtain ⟨r, hr⟩ := hdvd
  rw [HnqEven_eq_hnqCore (r := r) (m := m) (by omega) (by omega) (by omega)]
  exact interiorFace_card_le_hnqCore (by omega) (Or.inl (by omega)) (by omega)

/-- **Example 3.1 (even `q ≥ 4`)**: the exact proximity of `HnqEven q n` is
$$\pi(H_{n,q}) = \frac{n + 5}{8} + \frac{q^2 - 4q + 5}{8(n - 1)}.$$ -/
theorem proximity_HnqEven {q n : ℕ} (hq : 4 ≤ q) (hqe : Even q)
    (hnq : q ≤ n) (hdvd : 4 ∣ n - q) :
    proximity (HnqEven q n) =
      ((n : ℝ) + 5) / 8 + ((q : ℝ) ^ 2 - 4 * (q : ℝ) + 5) / (8 * ((n : ℝ) - 1)) := by
  obtain ⟨m, hm_eq⟩ := hqe
  obtain ⟨r, hr⟩ := hdvd
  have hq_eq : q = 2 * m := by omega
  have hn_eq : n = 4 * r + q := by omega
  rw [proximity_def, Fintype.card_fin, HnqEven_eq_hnqCore (by omega) hq_eq hn_eq,
    graphWeight_hnqCore (by omega) (Or.inl hq_eq) hn_eq]
  have hdiv : q ^ 2 / 4 = m ^ 2 := by
    have : q ^ 2 = 4 * m ^ 2 := by rw [hq_eq]; ring
    omega
  rw [hdiv]
  have hden : (n : ℝ) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
    linarith
  have hqR : (q : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hq_eq
  have hnR : (n : ℝ) = 4 * (r : ℝ) + 2 * (m : ℝ) := by
    have : n = 4 * r + 2 * m := by omega
    exact_mod_cast this
  push_cast
  rw [div_add_div _ _ (by norm_num : (8 : ℝ) ≠ 0) (mul_ne_zero (by norm_num) hden),
    div_eq_div_iff hden (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hden)),
    hqR, hnR]
  ring

/-- For even `q ≥ 4`, the Theorem 3.7 upper bound exceeds `proximity (HnqEven q n)` by strictly
less than `1 / 4`. -/
theorem thm37Bound_sub_proximity_HnqEven_lt_quarter {q n : ℕ} (hq : 4 ≤ q) (hqe : Even q)
    (hnq : q ≤ n) (hdvd : 4 ∣ n - q) :
    (((n : ℝ) + 5) / 8 + ((q : ℝ) ^ 2 - 4 * (q : ℝ) + 9) / (8 * ((n : ℝ) - 1))) -
      proximity (HnqEven q n) < 1 / 4 := by
  rw [proximity_HnqEven hq hqe hnq hdvd]
  have hden : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
    linarith
  have hn3 : (3 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
    linarith
  have hdiff :
      (((n : ℝ) + 5) / 8 + ((q : ℝ) ^ 2 - 4 * (q : ℝ) + 9) / (8 * ((n : ℝ) - 1))) -
        (((n : ℝ) + 5) / 8 + ((q : ℝ) ^ 2 - 4 * (q : ℝ) + 5) / (8 * ((n : ℝ) - 1))) =
      1 / (2 * ((n : ℝ) - 1)) := by
    have hden0 : (n : ℝ) - 1 ≠ 0 := hden.ne'
    field_simp
    ring
  rw [hdiff, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

end EvenExample

/-! ### Example 3.1 (Part 2): Odd Maximum Face Length `q ≥ 5` (Refutation and Repair) -/

section OddExample

/-- The $2$-connected outerplanar graph $H_{n,q}$ for odd $q \ge 5$ (Example 3.1), labeled in
cyclic order along its outer Hamiltonian cycle: $a_i \mapsto i$ for $0 \le i < (n - 1) / 2$ and
$b_j \mapsto n - 1 - j$ for $0 \le j < (n + 1) / 2$, with vertical chords $a_i b_i$ for
$i \le (n - q) / 4$ and slanted chords $a_i b_{i+1}$ for
$(n + q - 2) / 4 - 1 \le i < (n - 1) / 2$. -/
@[expose] def HnqOdd (q n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧
      ((cycleGraph n).Adj u v ∨
        (u.val + v.val = n - 1 ∧ min u.val v.val ≤ (n - q) / 4) ∨
        (u.val + v.val = n - 2 ∧ (n + q - 2) / 4 - 1 ≤ min u.val v.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with hc | ⟨hs, hm⟩ | ⟨hs, hm⟩
    · exact Or.inl hc.symm
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma HnqOdd_adj {q n : ℕ} {u v : Fin n} :
    (HnqOdd q n).Adj u v ↔
      u ≠ v ∧
        ((cycleGraph n).Adj u v ∨
          (u.val + v.val = n - 1 ∧ min u.val v.val ≤ (n - q) / 4) ∨
          (u.val + v.val = n - 2 ∧ (n + q - 2) / 4 - 1 ≤ min u.val v.val)) :=
  Iff.rfl

private lemma HnqOdd_eq_hnqCore {q n r m : ℕ} (hm : 2 ≤ m) (hq : q = 2 * m + 1)
    (hn : n = 4 * r + q) :
    HnqOdd q n = hnqCore r m n (4 * r + 2 * m - 1) := by
  ext u v
  simp only [HnqOdd, hnqCore]
  have h1 : (n - q) / 4 = r := by omega
  have h2 : (n + q - 2) / 4 - 1 = r + m - 1 := by omega
  have h3 : 4 * r + 2 * m - 1 = n - 2 := by omega
  rw [h1, h2, h3]

/-- `HnqOdd q n` has non-crossing edges in the canonical cyclic order on `Fin n`. -/
theorem hasNoncrossingEdges_HnqOdd {q n : ℕ} (hq : 5 ≤ q) (hqo : Odd q)
    (hnq : q ≤ n) (hdvd : 4 ∣ n - q) :
    (HnqOdd q n).HasNoncrossingEdges := by
  obtain ⟨m, rfl⟩ := hqo
  obtain ⟨r, hr⟩ := hdvd
  rw [HnqOdd_eq_hnqCore (r := r) (m := m) (by omega) rfl (by omega)]
  exact hasNoncrossingEdges_hnqCore (by omega) (Or.inr rfl) (by omega)

/-- `HnqOdd q n` is outerplanar. -/
theorem isOuterplanar_HnqOdd {q n : ℕ} (hq : 5 ≤ q) (hqo : Odd q)
    (hnq : q ≤ n) (hdvd : 4 ∣ n - q) :
    (HnqOdd q n).IsOuterplanar :=
  (hasNoncrossingEdges_HnqOdd hq hqo hnq hdvd).isOuterplanar

/-- `HnqOdd q n` is `2`-vertex-connected. -/
theorem isVertexConnected_HnqOdd {q n : ℕ} (hq : 5 ≤ q) (hqo : Odd q)
    (hnq : q ≤ n) (hdvd : 4 ∣ n - q) :
    (HnqOdd q n).IsVertexConnected 2 := by
  obtain ⟨m, rfl⟩ := hqo
  obtain ⟨r, hr⟩ := hdvd
  rw [HnqOdd_eq_hnqCore (r := r) (m := m) (by omega) rfl (by omega)]
  exact isVertexConnected_two_of_cycleGraph_le (by omega) (cycleGraph_le_hnqCore _ _ _ _)

/-- Every interior face of `HnqOdd q n` has length at most `q`. -/
theorem interiorFace_card_le_HnqOdd {q n : ℕ} (hq : 5 ≤ q) (hqo : Odd q)
    (hnq : q ≤ n) (hdvd : 4 ∣ n - q) :
    ∀ F : InteriorFace (HnqOdd q n), F.1.card ≤ q := by
  obtain ⟨m, rfl⟩ := hqo
  obtain ⟨r, hr⟩ := hdvd
  rw [HnqOdd_eq_hnqCore (r := r) (m := m) (by omega) rfl (by omega)]
  exact interiorFace_card_le_hnqCore (by omega) (Or.inr rfl) (by omega)

/-- The proximity expression stated in the source paper for `HnqOdd q n` (odd `q ≥ 5`):
$\frac{n + 3}{8} + \frac{q^2 - 2q - 1}{8(n - 1)}$. -/
@[expose] noncomputable def claimedHnqOddFormula (q n : ℕ) : ℝ :=
  ((n : ℝ) + 3) / 8 + ((q : ℝ) ^ 2 - 2 * (q : ℝ) - 1) / (8 * ((n : ℝ) - 1))

lemma claimedHnqOddFormula_def (q n : ℕ) :
    claimedHnqOddFormula q n =
      ((n : ℝ) + 3) / 8 + ((q : ℝ) ^ 2 - 2 * (q : ℝ) - 1) / (8 * ((n : ℝ) - 1)) :=
  rfl

/-- **Example 3.1 (odd `q ≥ 5`, sharp repaired formula)**: the exact proximity of `HnqOdd q n` is
$$\pi(H_{n,q}) = \frac{n + 3}{8} + \frac{q^2 - 2q + 1}{8(n - 1)}.$$ -/
theorem proximity_HnqOdd_eq {q n : ℕ} (hq : 5 ≤ q) (hqo : Odd q)
    (hnq : q ≤ n) (hdvd : 4 ∣ n - q) :
    proximity (HnqOdd q n) =
      ((n : ℝ) + 3) / 8 + ((q : ℝ) ^ 2 - 2 * (q : ℝ) + 1) / (8 * ((n : ℝ) - 1)) := by
  obtain ⟨m, hm_eq⟩ := hqo
  obtain ⟨r, hr⟩ := hdvd
  have hn_eq : n = 4 * r + q := by omega
  rw [proximity_def, Fintype.card_fin, HnqOdd_eq_hnqCore (by omega) hm_eq hn_eq,
    graphWeight_hnqCore (by omega) (Or.inr hm_eq) hn_eq]
  have hdiv : q ^ 2 / 4 = m * (m + 1) := by
    have : q ^ 2 = 4 * (m * (m + 1)) + 1 := by rw [hm_eq]; ring
    omega
  rw [hdiv]
  have hden : (n : ℝ) - 1 ≠ 0 := by
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 5 ≤ n)
    linarith
  have hqR : (q : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm_eq
  have hnR : (n : ℝ) = 4 * (r : ℝ) + 2 * (m : ℝ) + 1 := by
    have : n = 4 * r + 2 * m + 1 := by omega
    exact_mod_cast this
  push_cast
  rw [div_add_div _ _ (by norm_num : (8 : ℝ) ≠ 0) (mul_ne_zero (by norm_num) hden),
    div_eq_div_iff hden (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hden)),
    hqR, hnR]
  ring

/-- **Refutation of the odd-`q` formula in Example 3.1**: for every odd `q ≥ 5` and every `n ≥ q`
with `4 ∣ n - q`, `proximity (HnqOdd q n)` strictly exceeds `claimedHnqOddFormula q n` by
`1 / (4 * (n - 1))`, so the stated formula fails for all admissible `(q, n)`. -/
theorem proximity_HnqOdd_ne_claimed {q n : ℕ} (hq : 5 ≤ q) (hqo : Odd q)
    (hnq : q ≤ n) (hdvd : 4 ∣ n - q) :
    proximity (HnqOdd q n) ≠ claimedHnqOddFormula q n := by
  rw [proximity_HnqOdd_eq hq hqo hnq hdvd, claimedHnqOddFormula_def]
  have hden : (0 : ℝ) < 8 * ((n : ℝ) - 1) := by
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 5 ≤ n)
    linarith
  intro heq
  have hsub :
      (((n : ℝ) + 3) / 8 + ((q : ℝ) ^ 2 - 2 * (q : ℝ) + 1) / (8 * ((n : ℝ) - 1))) -
        (((n : ℝ) + 3) / 8 + ((q : ℝ) ^ 2 - 2 * (q : ℝ) - 1) / (8 * ((n : ℝ) - 1))) = 0 :=
    sub_eq_zero.mpr heq
  have hcalc :
      (((n : ℝ) + 3) / 8 + ((q : ℝ) ^ 2 - 2 * (q : ℝ) + 1) / (8 * ((n : ℝ) - 1))) -
        (((n : ℝ) + 3) / 8 + ((q : ℝ) ^ 2 - 2 * (q : ℝ) - 1) / (8 * ((n : ℝ) - 1))) =
      2 / (8 * ((n : ℝ) - 1)) := by
    have hden0 : 8 * ((n : ℝ) - 1) ≠ 0 := hden.ne'
    field_simp
    ring
  rw [hcalc] at hsub
  have hpos : (0 : ℝ) < 2 / (8 * ((n : ℝ) - 1)) := div_pos (by norm_num) hden
  linarith

/-- For odd `q ≥ 5`, the Theorem 3.7 upper bound still exceeds `proximity (HnqOdd q n)` by
strictly less than `1 / 4`. -/
theorem thm37Bound_sub_proximity_HnqOdd_lt_quarter {q n : ℕ} (hq : 5 ≤ q) (hqo : Odd q)
    (hnq : q ≤ n) (hdvd : 4 ∣ n - q) :
    (((n : ℝ) + 5) / 8 + ((q : ℝ) ^ 2 - 4 * (q : ℝ) + 9) / (8 * ((n : ℝ) - 1))) -
      proximity (HnqOdd q n) < 1 / 4 := by
  rw [proximity_HnqOdd_eq hq hqo hnq hdvd]
  have hden : (0 : ℝ) < 8 * ((n : ℝ) - 1) := by
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 5 ≤ n)
    linarith
  have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hdiff :
      (((n : ℝ) + 5) / 8 + ((q : ℝ) ^ 2 - 4 * (q : ℝ) + 9) / (8 * ((n : ℝ) - 1))) -
        (((n : ℝ) + 3) / 8 + ((q : ℝ) ^ 2 - 2 * (q : ℝ) + 1) / (8 * ((n : ℝ) - 1))) =
      1 / 4 + (8 - 2 * (q : ℝ)) / (8 * ((n : ℝ) - 1)) := by
    have hden0 : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hdiff]
  have hneg : (8 - 2 * (q : ℝ)) / (8 * ((n : ℝ) - 1)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) hden
  linarith

end OddExample

end Papers.arxiv_2508_10077
