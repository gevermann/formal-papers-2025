module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2512_17071.InverseLimit

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Zig-Zag Counterexample to Lemma `basic`

Formalizes the explicit Case-1 counterexample (`zigZagCycle`, `zigZagProj`,
`lemma_basic_counterexample`) showing that Lemma `basic` of Kun–Tóth (`arXiv:2512.17071`) fails
for general `d`-proper sequences without local-bijection control: `(zigZagCycle, zigZagProj)` is
a connected `2`-proper sequence whose inverse limit is `λ`-a.e. `1`-regular and violates
`(1/2) ∫ deg dλ = η(univ)`.

Proven under standard Lean axioms.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2512_17071

section ZigZagCounterexample

/-- Connected `2`-regular cycle `C_{3^(n+1)}` on `Fin (3 ^ (n + 1))`. -/
def zigZagCycle (n : ℕ) : SimpleGraph (Fin (3 ^ (n + 1))) where
  Adj u v := u ≠ v ∧ ((u.1 + 1) % 3 ^ (n + 1) = v.1 ∨ (v.1 + 1) % 3 ^ (n + 1) = u.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma zigZagCycle_adj (n : ℕ) (u v : Fin (3 ^ (n + 1))) :
    (zigZagCycle n).Adj u v ↔
      u ≠ v ∧ ((u.1 + 1) % 3 ^ (n + 1) = v.1 ∨ (v.1 + 1) % 3 ^ (n + 1) = u.1) := by rfl

/-- Folding homomorphism `C_{3^(n+2)} → C_{3^(n+1)}`: `3q ↦ q`, `3q + 1 ↦ q + 1`, `3q + 2 ↦ q`. -/
def zigZagProj (n : ℕ) (u : Fin (3 ^ (n + 1 + 1))) : Fin (3 ^ (n + 1)) :=
  ⟨if u.1 % 3 = 1 then (u.1 / 3 + 1) % 3 ^ (n + 1) else u.1 / 3, by
    split_ifs
    · exact Nat.mod_lt _ (pow_pos (by decide) _)
    · have hu : u.1 < 3 ^ (n + 1) * 3 := by rw [← pow_succ 3 (n + 1)]; exact u.2
      omega⟩

lemma zigZagProj_def (n : ℕ) (u : Fin (3 ^ (n + 1 + 1))) :
    zigZagProj n u =
      ⟨if u.1 % 3 = 1 then (u.1 / 3 + 1) % 3 ^ (n + 1) else u.1 / 3, by
        split_ifs
        · exact Nat.mod_lt _ (pow_pos (by decide) _)
        · have hu : u.1 < 3 ^ (n + 1) * 3 := by rw [← pow_succ 3 (n + 1)]; exact u.2
          omega⟩ := by rfl

private lemma three_pow_ge_three (n : ℕ) : 3 ≤ 3 ^ (n + 1) := by
  have hp : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide); rw [pow_succ]; omega

private def cycSucc {M : ℕ} (hM : 3 ≤ M) (u : Fin M) : Fin M :=
  ⟨(u.1 + 1) % M, Nat.mod_lt _ (by omega)⟩

private def cycPred {M : ℕ} (hM : 3 ≤ M) (u : Fin M) : Fin M :=
  ⟨(u.1 + (M - 1)) % M, Nat.mod_lt _ (by omega)⟩

private lemma cycPred_cycSucc {M : ℕ} (hM : 3 ≤ M) (u : Fin M) :
    cycPred hM (cycSucc hM u) = u := by
  ext; have := u.2; simp only [cycPred, cycSucc, Nat.mod_add_mod]
  rw [show u.1 + 1 + (M - 1) = u.1 + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma cycSucc_cycPred {M : ℕ} (hM : 3 ≤ M) (u : Fin M) :
    cycSucc hM (cycPred hM u) = u := by
  ext; have := u.2; simp only [cycSucc, cycPred, Nat.mod_add_mod]
  rw [show u.1 + (M - 1) + 1 = u.1 + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma cycSucc_ne {M : ℕ} (hM : 3 ≤ M) (u : Fin M) : cycSucc hM u ≠ u := by
  intro h; have h1 := congrArg Fin.val h; have := u.2; simp only [cycSucc] at h1
  by_cases htop : u.1 + 1 < M
  · rw [Nat.mod_eq_of_lt htop] at h1; omega
  · rw [show u.1 + 1 = M by omega, Nat.mod_self] at h1; omega

private lemma cycSucc_ne_cycPred {M : ℕ} (hM : 3 ≤ M) (u : Fin M) :
    cycSucc hM u ≠ cycPred hM u := by
  intro h; have h2 : cycSucc hM (cycSucc hM u) = u := by rw [h, cycSucc_cycPred]
  have h1 := congrArg Fin.val h2; have hu := u.2; simp only [cycSucc, Nat.mod_add_mod] at h1
  by_cases hlt : u.1 + 2 < M
  · rw [Nat.mod_eq_of_lt hlt] at h1; omega
  · rw [show u.1 + 2 = M + (u.1 + 2 - M) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)] at h1; omega

private lemma zigZagCycle_adj_iff {n : ℕ} {u v : Fin (3 ^ (n + 1))} :
    (zigZagCycle n).Adj u v ↔
      v = cycSucc (three_pow_ge_three n) u ∨ v = cycPred (three_pow_ge_three n) u := by
  let hN := three_pow_ge_three n
  refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun h1 ↦ Or.inl (Fin.ext h1.symm)) fun h2 ↦ Or.inr ?_, ?_⟩
  · have hs : cycSucc hN v = u := Fin.ext h2; rw [← hs, cycPred_cycSucc]
  · rintro (rfl | rfl)
    · exact ⟨(cycSucc_ne hN u).symm, Or.inl rfl⟩
    · refine ⟨fun h ↦ cycSucc_ne hN u ?_, Or.inr (congrArg Fin.val (cycSucc_cycPred hN u))⟩
      calc cycSucc hN u = cycSucc hN (cycPred hN u) := by rw [← h]
        _ = u := cycSucc_cycPred hN u

lemma connected_zigZagCycle (n : ℕ) : (zigZagCycle n).Connected := by
  have : Nonempty (Fin (3 ^ (n + 1))) := ⟨⟨0, pow_pos (by decide) _⟩⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  suffices h0 : ∀ w : Fin (3 ^ (n + 1)),
      (zigZagCycle n).Reachable ⟨0, pow_pos (by decide) _⟩ w from
    (h0 u).symm.trans (h0 v)
  intro ⟨k, hk⟩; induction k with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    have hk' : k < 3 ^ (n + 1) := Nat.lt_of_succ_lt hk
    have hstep : (zigZagCycle n).Adj ⟨k, hk'⟩ ⟨k + 1, hk⟩ := by
      rw [show (⟨k + 1, hk⟩ : Fin (3 ^ (n + 1))) = cycSucc (three_pow_ge_three n) ⟨k, hk'⟩ from
        Fin.ext (Nat.mod_eq_of_lt hk).symm]
      exact zigZagCycle_adj_iff.mpr (Or.inl rfl)
    exact (ih hk').trans hstep.reachable

private lemma zz_mul3_lt {n} (q : Fin (3 ^ (n + 1))) (r : ℕ) (hr : r < 3) :
    3 * q.1 + r < 3 ^ (n + 1 + 1) := by have := q.2; rw [pow_succ 3 (n + 1)]; omega

private def zzMk {n : ℕ} (q : Fin (3 ^ (n + 1))) (r : Fin 3) : Fin (3 ^ (n + 1 + 1)) :=
  ⟨3 * q.1 + r.1, zz_mul3_lt q r.1 r.2⟩

private lemma zzMk_eq_of_mod {n : ℕ} (u : Fin (3 ^ (n + 1 + 1))) :
    ∃ q : Fin (3 ^ (n + 1)), ∃ r : Fin 3, u = zzMk q r ∧ q.1 = u.1 / 3 ∧ r.1 = u.1 % 3 := by
  have hpow : 3 ^ (n + 1 + 1) = 3 ^ (n + 1) * 3 := pow_succ 3 (n + 1)
  have hu3 : u.1 < 3 ^ (n + 1) * 3 := hpow ▸ u.2
  refine ⟨⟨u.1 / 3, by omega⟩, ⟨u.1 % 3, Nat.mod_lt _ (by decide)⟩, Fin.ext ?_, rfl, rfl⟩
  dsimp [zzMk]; omega

private lemma zigZagProj_zzMk {n : ℕ} (q : Fin (3 ^ (n + 1))) :
    zigZagProj n (zzMk q 0) = q ∧ zigZagProj n (zzMk q 1) = cycSucc (three_pow_ge_three n) q ∧
      zigZagProj n (zzMk q 2) = q := by
  have hv0 : (zzMk q 0).1 = 3 * q.1 := by simp [zzMk]
  have hv1 : (zzMk q 1).1 = 3 * q.1 + 1 := by simp [zzMk]
  have hv2 : (zzMk q 2).1 = 3 * q.1 + 2 := by simp [zzMk]
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
  · dsimp [zigZagProj]
    rw [hv0, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    exact Nat.mul_div_right _ (by decide)
  · dsimp [zigZagProj, cycSucc]
    rw [hv1, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    rw [show (3 * q.1 + 1) / 3 = q.1 by omega]
  · dsimp [zigZagProj]
    rw [hv2, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    exact show (3 * q.1 + 2) / 3 = q.1 by omega

private lemma cycSucc_zzMk {n : ℕ} (q : Fin (3 ^ (n + 1))) :
    cycSucc (three_pow_ge_three (n + 1)) (zzMk q 0) = zzMk q 1 ∧
    cycSucc (three_pow_ge_three (n + 1)) (zzMk q 1) = zzMk q 2 ∧
    cycSucc (three_pow_ge_three (n + 1)) (zzMk q 2) =
      zzMk (cycSucc (three_pow_ge_three n) q) 0 := by
  have hpow : 3 ^ (n + 1 + 1) = 3 ^ (n + 1) * 3 := pow_succ 3 (n + 1)
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;> dsimp [cycSucc, zzMk]
  · rw [Nat.mod_eq_of_lt (by have := q.2; rw [hpow]; omega)]
  · rw [Nat.mod_eq_of_lt (by have := q.2; rw [hpow]; omega)]
  · simp only [hpow]; have hq := q.2
    by_cases hqlt : q.1 + 1 < 3 ^ (n + 1)
    · rw [Nat.mod_eq_of_lt hqlt, Nat.mod_eq_of_lt (by omega)]; omega
    · have hqeq : q.1 + 1 = 3 ^ (n + 1) := by omega
      rw [hqeq, Nat.mod_self, show 3 * q.1 + 2 + 1 = 3 ^ (n + 1) * 3 by omega, Nat.mod_self]

private lemma cycPred_zzMk {n : ℕ} (q : Fin (3 ^ (n + 1))) :
    cycPred (three_pow_ge_three (n + 1)) (zzMk q 0) =
      zzMk (cycPred (three_pow_ge_three n) q) 2 ∧
    cycPred (three_pow_ge_three (n + 1)) (zzMk q 1) = zzMk q 0 ∧
    cycPred (three_pow_ge_three (n + 1)) (zzMk q 2) = zzMk q 1 := by
  let hN := three_pow_ge_three n
  refine ⟨?_, ?_, ?_⟩
  · have h := (cycSucc_zzMk (cycPred hN q)).2.2
    rw [cycSucc_cycPred] at h; rw [← h, cycPred_cycSucc]
  · rw [← (cycSucc_zzMk q).1, cycPred_cycSucc]
  · rw [← (cycSucc_zzMk q).2.1, cycPred_cycSucc]

private lemma zigZagProj_hom (n : ℕ) (u v : Fin (3 ^ (n + 1 + 1)))
    (huv : (zigZagCycle (n + 1)).Adj u v) :
    (zigZagCycle n).Adj (zigZagProj n u) (zigZagProj n v) := by
  suffices hstep : ∀ w : Fin (3 ^ (n + 1 + 1)), (zigZagCycle n).Adj (zigZagProj n w)
      (zigZagProj n (cycSucc (three_pow_ge_three (n + 1)) w)) by
    rcases zigZagCycle_adj_iff.mp huv with rfl | rfl
    · exact hstep u
    · simpa [cycSucc_cycPred] using (hstep (cycPred (three_pow_ge_three (n + 1)) u)).symm
  intro w; obtain ⟨q, r, rfl, _, _⟩ := zzMk_eq_of_mod w
  rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
  · rw [(cycSucc_zzMk q).1, (zigZagProj_zzMk q).1, (zigZagProj_zzMk q).2.1]
    exact zigZagCycle_adj_iff.mpr (Or.inl rfl)
  · rw [(cycSucc_zzMk q).2.1, (zigZagProj_zzMk q).2.1, (zigZagProj_zzMk q).2.2]
    exact (zigZagCycle_adj_iff.mpr (Or.inl rfl)).symm
  · rw [(cycSucc_zzMk q).2.2, (zigZagProj_zzMk q).2.2,
      (zigZagProj_zzMk (cycSucc (three_pow_ge_three n) q)).1]
    exact zigZagCycle_adj_iff.mpr (Or.inl rfl)

private lemma zigZagProj_preimage_eq (n : ℕ) (q : Fin (3 ^ (n + 1))) :
    {u : Fin (3 ^ (n + 1 + 1)) | zigZagProj n u = q} =
      {zzMk q 0, zzMk (cycPred (three_pow_ge_three n) q) 1, zzMk q 2} := by
  ext u; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hu ↦ ?_, ?_⟩
  · obtain ⟨k, r, rfl, _, _⟩ := zzMk_eq_of_mod u
    rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
    · rw [(zigZagProj_zzMk k).1] at hu; left; rw [hu]
    · rw [(zigZagProj_zzMk k).2.1] at hu
      have hk : k = cycPred (three_pow_ge_three n) q := by rw [← hu, cycPred_cycSucc]
      right; left; rw [hk]
    · rw [(zigZagProj_zzMk k).2.2] at hu; right; right; rw [hu]
  · rintro (rfl | rfl | rfl)
    · exact (zigZagProj_zzMk q).1
    · rw [(zigZagProj_zzMk _).2.1, cycSucc_cycPred]
    · exact (zigZagProj_zzMk q).2.2

private lemma zigZagProj_preimage_ncard (n : ℕ) (q : Fin (3 ^ (n + 1))) :
    {u : Fin (3 ^ (n + 1 + 1)) | zigZagProj n u = q}.ncard = 3 := by
  rw [zigZagProj_preimage_eq]
  have h12 : zzMk q 0 ∉ ({zzMk (cycPred (three_pow_ge_three n) q) 1, zzMk q 2} : Set _) := by
    rintro (h | h) <;> have hv := congrArg Fin.val h <;> dsimp [zzMk] at hv <;> omega
  have h23 : zzMk (cycPred (three_pow_ge_three n) q) 1 ≠ zzMk q 2 := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [zzMk] at hv; omega
  rw [Set.ncard_insert_of_notMem h12 (Set.toFinite _), Set.ncard_pair h23]

private lemma zigZagProj_edge_preimage_succ_ncard (n : ℕ) (q : Fin (3 ^ (n + 1))) :
    {p : Fin (3 ^ (n + 1 + 1)) × Fin (3 ^ (n + 1 + 1)) |
      (zigZagCycle (n + 1)).Adj p.1 p.2 ∧
        zigZagProj n p.1 = q ∧ zigZagProj n p.2 = cycSucc (three_pow_ge_three n) q}.ncard = 3 := by
  let hN := three_pow_ge_three n; let hN1 := three_pow_ge_three (n + 1)
  let u0 := zzMk q 0; let u1 := zzMk (cycPred hN q) 1; let u2 := zzMk q 2
  have hs0 : zigZagProj n (cycSucc hN1 u0) = cycSucc hN q := by
    rw [(cycSucc_zzMk q).1, (zigZagProj_zzMk q).2.1]
  have hp0 : zigZagProj n (cycPred hN1 u0) = cycPred hN q := by
    rw [(cycPred_zzMk q).1, (zigZagProj_zzMk _).2.2]
  have hs1 : zigZagProj n (cycSucc hN1 u1) = cycPred hN q := by
    rw [(cycSucc_zzMk _).2.1, (zigZagProj_zzMk _).2.2]
  have hp1 : zigZagProj n (cycPred hN1 u1) = cycPred hN q := by
    rw [(cycPred_zzMk _).2.1, (zigZagProj_zzMk _).1]
  have hs2 : zigZagProj n (cycSucc hN1 u2) = cycSucc hN q := by
    rw [(cycSucc_zzMk q).2.2, (zigZagProj_zzMk _).1]
  have hp2 : zigZagProj n (cycPred hN1 u2) = cycSucc hN q := by
    rw [(cycPred_zzMk q).2.2, (zigZagProj_zzMk q).2.1]
  have he_eq : {p : Fin (3 ^ (n + 1 + 1)) × Fin (3 ^ (n + 1 + 1)) |
      (zigZagCycle (n + 1)).Adj p.1 p.2 ∧
        zigZagProj n p.1 = q ∧ zigZagProj n p.2 = cycSucc hN q} =
      {(u0, cycSucc hN1 u0), (u2, cycPred hN1 u2), (u2, cycSucc hN1 u2)} := by
    ext ⟨u, v⟩; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hadj, hpu, hpv⟩
      have hu_mem : u ∈ {w | zigZagProj n w = q} := hpu
      rw [zigZagProj_preimage_eq] at hu_mem
      rcases zigZagCycle_adj_iff.mp hadj with rfl | rfl <;> rcases hu_mem with rfl | rfl | rfl
      · exact Or.inl rfl
      · rw [hs1] at hpv; exact absurd hpv.symm (cycSucc_ne_cycPred hN q)
      · exact Or.inr (Or.inr rfl)
      · rw [hp0] at hpv; exact absurd hpv.symm (cycSucc_ne_cycPred hN q)
      · rw [hp1] at hpv; exact absurd hpv.symm (cycSucc_ne_cycPred hN q)
      · exact Or.inr (Or.inl rfl)
    · rintro (h | h | h) <;> rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
      · exact ⟨zigZagCycle_adj_iff.mpr (Or.inl rfl), (zigZagProj_zzMk q).1, hs0⟩
      · exact ⟨zigZagCycle_adj_iff.mpr (Or.inr rfl), (zigZagProj_zzMk q).2.2, hp2⟩
      · exact ⟨zigZagCycle_adj_iff.mpr (Or.inl rfl), (zigZagProj_zzMk q).2.2, hs2⟩
  have h12 : (u0, cycSucc hN1 u0) ∉ ({(u2, cycPred hN1 u2), (u2, cycSucc hN1 u2)} : Set _) := by
    rintro (h | h) <;> have hf := congrArg (fun x ↦ x.1.1) h <;>
      dsimp [u0, u2, zzMk] at hf <;> omega
  have h23 : (u2, cycPred hN1 u2) ≠ (u2, cycSucc hN1 u2) := fun h ↦
    (cycSucc_ne_cycPred hN1 u2).symm (congrArg Prod.snd h)
  rw [he_eq, Set.ncard_insert_of_notMem h12 (Set.toFinite _), Set.ncard_pair h23]

theorem isDProperSeq_zigZag : IsDProperSeq zigZagCycle zigZagProj 2 := by
  rw [isDProperSeq_def]
  refine ⟨zigZagProj_hom, fun n u ↦ ?_, fun _ ↦ 3, fun _ ↦ ⟨by simp, ?_⟩,
    zigZagProj_preimage_ncard, fun n u v huv ↦ ?_⟩
  · have hs : (zigZagCycle n).neighborSet u =
        {cycSucc (three_pow_ge_three n) u, cycPred (three_pow_ge_three n) u} := by
      ext v; simp [SimpleGraph.mem_neighborSet, zigZagCycle_adj_iff]
    rw [hs, Set.ncard_pair (cycSucc_ne_cycPred (three_pow_ge_three n) u)]
  · simp [pow_succ, mul_comm]
  · rcases zigZagCycle_adj_iff.mp huv with rfl | rfl
    · exact zigZagProj_edge_preimage_succ_ncard n u
    · have hswap : {p : Fin (3 ^ (n + 1 + 1)) × Fin (3 ^ (n + 1 + 1)) |
          (zigZagCycle (n + 1)).Adj p.1 p.2 ∧
            zigZagProj n p.1 = u ∧ zigZagProj n p.2 = cycPred (three_pow_ge_three n) u}.ncard =
          {p : Fin (3 ^ (n + 1 + 1)) × Fin (3 ^ (n + 1 + 1)) |
            (zigZagCycle (n + 1)).Adj p.1 p.2 ∧
              zigZagProj n p.1 = cycPred (three_pow_ge_three n) u ∧ zigZagProj n p.2 = u}.ncard :=
        Set.ncard_congr (fun p _ ↦ p.swap) (fun _ hp ↦ ⟨hp.1.symm, hp.2.2, hp.2.1⟩)
          (fun _ _ _ _ h ↦ Prod.swap_injective h)
          fun p ⟨hadj, h1, h2⟩ ↦ ⟨p.swap, ⟨hadj.symm, h2, h1⟩, Prod.swap_swap p⟩
      rw [hswap, show {p : Fin (3 ^ (n + 1 + 1)) × Fin (3 ^ (n + 1 + 1)) |
          (zigZagCycle (n + 1)).Adj p.1 p.2 ∧
            zigZagProj n p.1 = cycPred (three_pow_ge_three n) u ∧ zigZagProj n p.2 = u} =
          {p | (zigZagCycle (n + 1)).Adj p.1 p.2 ∧
            zigZagProj n p.1 = cycPred (three_pow_ge_three n) u ∧ zigZagProj n p.2 =
              cycSucc (three_pow_ge_three n) (cycPred (three_pow_ge_three n) u)} by
        simp [cycSucc_cycPred]]
      exact zigZagProj_edge_preimage_succ_ncard n (cycPred (three_pow_ge_three n) u)

private lemma zigZagProj_neighbor_eq_of_mod_ne_zero {m : ℕ}
    {u v w : Fin (3 ^ (m + 1 + 1))} (hu : u.1 % 3 ≠ 0)
    (hv : (zigZagCycle (m + 1)).Adj u v) (hw : (zigZagCycle (m + 1)).Adj u w) :
    zigZagProj m v = zigZagProj m w := by
  let hM1 := three_pow_ge_three (m + 1)
  have heq : zigZagProj m (cycSucc hM1 u) = zigZagProj m (cycPred hM1 u) := by
    obtain ⟨q, r, rfl, _, hr⟩ := zzMk_eq_of_mod u
    rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
    · simp [zzMk] at hu
    · rw [(cycSucc_zzMk q).2.1, (cycPred_zzMk q).2.1, (zigZagProj_zzMk q).2.2,
        (zigZagProj_zzMk q).1]
    · rw [(cycSucc_zzMk q).2.2, (cycPred_zzMk q).2.2, (zigZagProj_zzMk _).1,
        (zigZagProj_zzMk q).2.1]
  rcases zigZagCycle_adj_iff.mp hv with rfl | rfl <;>
    rcases zigZagCycle_adj_iff.mp hw with rfl | rfl <;> first | rfl | exact heq | exact heq.symm

private lemma zigZag_encard_neighborSet_ge_one
    (x : InvLimVert (fun n ↦ Fin (3 ^ (n + 1))) zigZagProj) :
    1 ≤ ((invLimGraph zigZagCycle zigZagProj).neighborSet x).encard := by
  let V : ℕ → Type := fun n ↦ Fin (3 ^ (n + 1))
  let N : ℕ → Type := fun n ↦ {u : V n | (zigZagCycle n).Adj (x.1 n) u}
  let g : ∀ ⦃m n : ℕ⦄, m ≤ n → N n → N m := fun m n h y ↦
    ⟨@bondSeq V zigZagProj m n h y.1, by
      change (zigZagCycle m).Adj (x.1 m) (@bondSeq V zigZagProj m n h y.1)
      rw [← @Topology.DirectedInverseLimit.bond ℕ _ V (bondSeq zigZagProj) x m n h]
      exact isDProperSeq_zigZag.adj_map h y.2⟩
  let _ : ∀ n, TopologicalSpace (N n) := fun _ ↦ ⊥
  have : ∀ n, DiscreteTopology (N n) := fun _ ↦ ⟨rfl⟩
  have : ∀ n, CompactSpace (N n) := fun _ ↦ Finite.compactSpace
  have : ∀ n, T2Space (N n) := fun _ ↦ DiscreteTopology.toT2Space
  have : ∀ n, Nonempty (N n) := fun n ↦
    ⟨⟨cycSucc (three_pow_ge_three n) (x.1 n), zigZagCycle_adj_iff.mpr (Or.inl rfl)⟩⟩
  obtain ⟨y⟩ := Topology.nonempty_directedInverseLimit (P := N) (f := g)
    (fun n u ↦ Subtype.ext (bondSeq_le_rfl zigZagProj _ u.1))
    (fun _ _ _ h12 h23 u ↦ Subtype.ext (bondSeq_trans zigZagProj h12 h23 u.1))
    (fun _ _ _ ↦ continuous_of_discreteTopology)
  let y' : InvLimVert V zigZagProj :=
    ⟨fun n ↦ (y.1 n).1, fun _ _ h ↦ congrArg Subtype.val (y.bond h)⟩
  exact Set.one_le_encard_iff_nonempty.mpr ⟨y', (invLimGraph_adj _ _).mpr fun n ↦ (y.1 n).2⟩

theorem ae_encard_neighborSet_zigZag :
    ∀ᵐ x ∂invLimVertexMeasure zigZagCycle zigZagProj isDProperSeq_zigZag,
      ((invLimGraph zigZagCycle zigZagProj).neighborSet x).encard = 1 := by
  let V : ℕ → Type := fun n ↦ Fin (3 ^ (n + 1))
  let μV := invLimVertexMeasure zigZagCycle zigZagProj isDProperSeq_zigZag
  let bad : Set (InvLimVert V zigZagProj) :=
    {x | ∃ m₀ : ℕ, ∀ k : ℕ, (x.1 (m₀ + k + 1)).1 % 3 = 0}
  have hbad_null : μV bad = 0 := by
    have hunion : bad = ⋃ m₀ : ℕ, {x : InvLimVert V zigZagProj |
        ∀ k : ℕ, (x.1 (m₀ + k + 1)).1 % 3 = 0} := by ext; simp [bad]
    rw [hunion]; refine measure_iUnion_null fun m₀ ↦ ?_
    let B : ∀ r : ℕ, Set (V (m₀ + r)) := fun r ↦
      {u | ∀ k : ℕ, (hk : k < r) →
        (@bondSeq V zigZagProj (m₀ + k + 1) (m₀ + r) (by omega) u).1 % 3 = 0}
    have hB_card : ∀ r : ℕ, (B r).ncard = 3 ^ (m₀ + 1) := fun r ↦ by
      induction r with
      | zero =>
        rw [show B 0 = Set.univ by ext u; simp [B], Set.ncard_univ,
          Nat.card_eq_fintype_card, Fintype.card_fin]
      | succ r ih =>
        let φ : V (m₀ + r) → V (m₀ + (r + 1)) := fun v ↦ zzMk v 0
        have hφ_inj : Function.Injective φ := fun v₁ v₂ h ↦
          Fin.ext (by have := congrArg Fin.val h; dsimp [φ, zzMk] at this; omega)
        have hbij : B (r + 1) = φ '' B r := by
          ext u; refine ⟨fun hu ↦ ?_, ?_⟩
          · have hv : zigZagProj (m₀ + r) u ∈ B r := fun k hk ↦ by
              have hb := hu k (Nat.lt_succ_of_lt hk)
              rwa [bondSeq_succ (V := V) zigZagProj (by omega : m₀ + k + 1 ≤ m₀ + r)] at hb
            have hmod : u.1 % 3 = 0 := by
              simpa [bondSeq_le_rfl] using hu r (Nat.lt_succ_self r)
            obtain ⟨q, s, rfl, _, hs⟩ := zzMk_eq_of_mod (n := m₀ + r) u
            have hs0 : s = 0 := Fin.ext (by omega)
            rw [hs0] at hv ⊢
            have hzz := (zigZagProj_zzMk (n := m₀ + r) q).1
            rw [hzz] at hv
            exact ⟨q, hv, rfl⟩
          · rintro ⟨v, hv, rfl⟩ k hk
            by_cases hkr : k = r
            · subst hkr; rw [bondSeq_le_rfl]; simp [φ, zzMk]
            · rw [bondSeq_succ (V := V) zigZagProj (by omega : m₀ + k + 1 ≤ m₀ + r),
                (zigZagProj_zzMk (n := m₀ + r) v).1]
              exact hv k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkr)
        rw [hbij, Set.ncard_image_of_injective _ hφ_inj, ih]
    have hsub : ∀ r : ℕ, {x : InvLimVert V zigZagProj | ∀ k : ℕ, (x.1 (m₀ + k + 1)).1 % 3 = 0} ⊆
        Topology.DirectedInverseLimit.proj (P := V) (f := bondSeq zigZagProj) (m₀ + r) ⁻¹' B r :=
      fun r x hx k _ ↦ by
        dsimp only [Set.mem_preimage, Topology.DirectedInverseLimit.proj_apply]
        rw [x.bond (by omega : m₀ + k + 1 ≤ m₀ + r)]
        exact hx k
    have hle : ∀ r : ℕ, μV {x : InvLimVert V zigZagProj | ∀ k : ℕ, (x.1 (m₀ + k + 1)).1 % 3 = 0} ≤
        ((3 : ℝ≥0∞)⁻¹) ^ r := fun r ↦ by
      refine (measure_mono (hsub r)).trans ?_
      rw [invLimVertexMeasure_proj isDProperSeq_zigZag (m₀ + r) (B r), hB_card r,
        Fintype.card_fin, show m₀ + r + 1 = (m₀ + 1) + r by omega, pow_add 3 (m₀ + 1) r,
        Nat.cast_mul, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))))
          (Or.inl (ENNReal.natCast_ne_top _)),
        mul_right_comm,
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide)))
          (ENNReal.natCast_ne_top _),
        one_mul, Nat.cast_pow, ENNReal.inv_pow]
      simp
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto'
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 : ℝ≥0∞)⁻¹) (by norm_num)) hle)
  have hae_not : ∀ᵐ x ∂μV, x ∉ bad := ae_iff.mpr (by simpa [bad] using hbad_null)
  refine hae_not.mono fun x hx ↦ ?_
  have hsub : ((invLimGraph zigZagCycle zigZagProj).neighborSet x).Subsingleton := by
    intro y hy z hz; refine Topology.DirectedInverseLimit.ext fun m ↦ ?_
    have hnot : ∃ k : ℕ, (x.1 (m + k + 1)).1 % 3 ≠ 0 := by
      by_contra h; exact hx ⟨m, fun k ↦ Classical.not_not.mp (not_exists.mp h k)⟩
    obtain ⟨k, hk⟩ := hnot
    have heq_s := zigZagProj_neighbor_eq_of_mod_ne_zero hk
      (((invLimGraph_adj _ _).mp hy) (m + k + 1))
      (((invLimGraph_adj _ _).mp hz) (m + k + 1))
    have heq_n : y.1 (m + k) = z.1 (m + k) := by
      have hyb := (y.bond (Nat.le_succ (m + k))).symm
      have hzb := (z.bond (Nat.le_succ (m + k))).symm
      rw [bondSeq_succ_self] at hyb hzb; exact hyb.trans (heq_s.trans hzb.symm)
    have hle : m ≤ m + k := Nat.le_add_right m k
    exact (y.bond hle).symm.trans ((congrArg _ heq_n).trans (z.bond hle))
  exact le_antisymm (Set.encard_le_one_iff_subsingleton.mpr hsub)
    (zigZag_encard_neighborSet_ge_one x)

/-- Explicit Case-1 counterexample to Lemma `basic` of Kun–Tóth (`\label{basic}`):
`(zigZagCycle, zigZagProj)` is a connected `2`-proper sequence whose inverse limit is a.e.
`1`-regular (not a.e. `2`-regular) and whose vertex-degree integral fails the edge-measure
normalization `(1/2) ∫ deg dλ = η(univ)`. -/
theorem lemma_basic_counterexample :
    (∀ n, (zigZagCycle n).Connected) ∧ IsDProperSeq zigZagCycle zigZagProj 2 ∧
    (∀ᵐ x ∂invLimVertexMeasure zigZagCycle zigZagProj isDProperSeq_zigZag,
      ((invLimGraph zigZagCycle zigZagProj).neighborSet x).encard = 1) ∧
    ¬ (∀ᵐ x ∂invLimVertexMeasure zigZagCycle zigZagProj isDProperSeq_zigZag,
      ((invLimGraph zigZagCycle zigZagProj).neighborSet x).ncard = 2) ∧
    (2 : ℝ≥0∞)⁻¹ * ∫⁻ x,
        ((invLimGraph zigZagCycle zigZagProj).neighborSet x).encard.toENNReal
        ∂invLimVertexMeasure zigZagCycle zigZagProj isDProperSeq_zigZag ≠
      invLimEdgeMeasure zigZagCycle zigZagProj isDProperSeq_zigZag Set.univ := by
  let μV := invLimVertexMeasure zigZagCycle zigZagProj isDProperSeq_zigZag
  let η := invLimEdgeMeasure zigZagCycle zigZagProj isDProperSeq_zigZag
  have : IsProbabilityMeasure μV := isProbabilityMeasure_invLimVertexMeasure _ _ _
  have : IsProbabilityMeasure η := isProbabilityMeasure_invLimEdgeMeasure _ _ _ (by omega)
  have hae := ae_encard_neighborSet_zigZag
  refine ⟨connected_zigZagCycle, isDProperSeq_zigZag, hae, ?_, ?_⟩
  · intro hae2
    obtain ⟨x, hx1, hx2⟩ := (hae.and hae2).exists
    have h1 : ((invLimGraph zigZagCycle zigZagProj).neighborSet x).ncard = 1 := by
      simp [Set.ncard, hx1]
    omega
  · have hint : ∫⁻ x, ((invLimGraph zigZagCycle zigZagProj).neighborSet x).encard.toENNReal ∂μV =
        (1 : ℝ≥0∞) := by
      have hae' : (fun x ↦ ((invLimGraph zigZagCycle zigZagProj).neighborSet x).encard.toENNReal)
          =ᵐ[μV] fun _ ↦ (1 : ℝ≥0∞) := hae.mono fun x hx ↦ by simp [hx]
      rw [lintegral_congr_ae hae', lintegral_const, measure_univ, mul_one]
    rw [hint, measure_univ, mul_one]; norm_num

end ZigZagCounterexample

end Papers.arxiv_2512_17071
