module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Lu, Wolfgang Steiner, Yuru Zou,
   "Hausdorff dimension of double‐base expansions and binary shifts with a hole",
   arXiv:2509.04227, https://arxiv.org/abs/2509.04227, DOI: https://doi.org/10.1112/blms.70344.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04227.Renormalization

/-!
# Primitive Periodic-Pair Combinatorics and Cross-Overlap Substitutions

This module proves the Fine--Wilf non-shift property for primitive binary words without conjugate
splits and constructs the maximal cross-overlap substitution inside $\Omega_{\mathbf{u}^\infty,
\mathbf{v}^\infty}$, establishing the combinatorial core of Proposition  in Lu,
Steiner, and Zou (`arXiv:2509.04227`).

## Main declarations

* `shift_periodicWord_ne_of_not_replicate_of_not_conj`: primitive words without conjugate splits
  have disjoint shift-orbits of periodic extensions.
* `exists_cross_overlap_subst_of_no_conj_split`: maximal cross-overlap lengths `1 ≤ n ≤ |v|`,
  `1 ≤ m ≤ |u|` and binary substitution `ψ` with `range ψ.evalSeq ⊆ holeShift u^∞ v^∞`.

## Source correspondence

* `uniquehd.tex` (`arXiv:2509.04227`):
  -  (combinatorial core, lines 1024--1058):
    `shift_periodicWord_ne_of_not_replicate_of_not_conj`,
    `exists_cross_overlap_subst_of_no_conj_split`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function PiNat Set SymbolicDynamics.FullShift
open scoped Topology

namespace Papers.arxiv_2509_04227

private theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private theorem fin2_le_one (i : Fin 2) : i ≤ 1 := by fin_cases i <;> decide
private theorem fin2_zero_le (i : Fin 2) : 0 ≤ i := by fin_cases i <;> decide
private theorem fin2_lt_iff {i j : Fin 2} : i < j ↔ i = 0 ∧ j = 1 := by
  fin_cases i <;> fin_cases j <;> decide

/-! ### 4. Primitive periodic-pair combinatorics -/

/-- If `u` and `v` are non-empty words that are not proper powers `(List.replicate k w).flatten`
(`k ≥ 2`) and share no conjugate split `u = u₁ ++ u₂`, `v = u₂ ++ u₁` (including `u₂ = []`), then
no shift of `periodicWord u` equals `periodicWord v` and vice versa. -/
theorem shift_periodicWord_ne_of_not_replicate_of_not_conj {u v : List (Fin 2)}
    (hu : u ≠ []) (hv : v ≠ [])
    (hu_prim : ∀ k ≥ 2, ∀ w : List (Fin 2), u ≠ (List.replicate k w).flatten)
    (hv_prim : ∀ k ≥ 2, ∀ w : List (Fin 2), v ≠ (List.replicate k w).flatten)
    (hno_conj : ∀ u₁ u₂ : List (Fin 2), u = u₁ ++ u₂ → v ≠ u₂ ++ u₁) :
    (∀ k : ℕ, shift k (periodicWord u) ≠ periodicWord v) ∧
      (∀ k : ℕ, shift k (periodicWord v) ≠ periodicWord u) := by
  have hper_gcd : ∀ {x : ℕ → Fin 2} {p q : ℕ}, 0 < p → 0 < q →
      (∀ i, x (i + p) = x i) → (∀ i, x (i + q) = x i) → ∀ i, x (i + Nat.gcd p q) = x i := by
    intro x p q hp hq hxp hxq
    have hrec : ∀ s p q : ℕ, p + q = s → 0 < p → 0 < q →
        (∀ i, x (i + p) = x i) → (∀ i, x (i + q) = x i) → ∀ i, x (i + Nat.gcd p q) = x i := by
      intro s
      induction s using Nat.strong_induction_on with
      | ind s ih =>
        intro p q hs hp hq hp_per hq_per
        rcases lt_trichotomy p q with hpq | rfl | hqp
        · have hsub : ∀ i, x (i + (q - p)) = x i := fun i ↦ by
            have h2 := hp_per (i + (q - p))
            rw [show i + (q - p) + p = i + q by omega] at h2
            exact h2.symm.trans (hq_per i)
          have hgcd : Nat.gcd p (q - p) = Nat.gcd p q := by
            conv_rhs => rw [show q = (q - p) + p by omega, Nat.gcd_add_self_right]
          simpa [hgcd] using ih (p + (q - p)) (by omega) p (q - p) rfl hp (by omega) hp_per hsub
        · simpa [Nat.gcd_self] using hp_per
        · have hsub : ∀ i, x (i + (p - q)) = x i := fun i ↦ by
            have h2 := hq_per (i + (p - q))
            rw [show i + (p - q) + q = i + p by omega] at h2
            exact h2.symm.trans (hp_per i)
          have hgcd : Nat.gcd (p - q) q = Nat.gcd p q := by
            rw [Nat.gcd_comm, Nat.gcd_comm p q]
            conv_rhs => rw [show p = (p - q) + q by omega, Nat.gcd_add_self_right]
          simpa [hgcd] using ih ((p - q) + q) (by omega) (p - q) q rfl (by omega) hq hsub hq_per
    exact hrec (p + q) p q rfl hp hq hxp hxq
  have hrep_of_period : ∀ {w : List (Fin 2)} {g : ℕ}, w ≠ [] → 0 < g → g ∣ w.length →
      (∀ i, periodicWord w (i + g) = periodicWord w i) →
      w = (List.replicate (w.length / g) (w.take g)).flatten := by
    intro w g hw hg hdiv hper
    have hwg : g ≤ w.length := Nat.le_of_dvd (List.length_pos_of_ne_nil hw) hdiv
    obtain ⟨q, hlen_eq⟩ := hdiv
    rw [show w.length / g = q by rw [hlen_eq, Nat.mul_div_cancel_left _ hg]]
    have hmul_per : ∀ m i, periodicWord w (i + m * g) = periodicWord w i :=
      Nat.rec (by simp) fun m ih i ↦ by rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
    refine List.ext_getElem (by
      simp [List.length_flatten, List.map_replicate, List.sum_replicate, List.length_take_of_le hwg,
        hlen_eq, Nat.mul_comm]) fun i hi1 hi2 ↦ ?_
    have hi_mod : i % g < g := Nat.mod_lt i hg
    have h1 := hmul_per (i / g) (i % g)
    rw [Nat.mod_add_div' i g, periodicWord_apply_of_lt hi1,
      periodicWord_apply_of_lt (hi_mod.trans_le hwg)] at h1
    have hq_pos : 1 ≤ q := by
      have hw_pos := List.length_pos_of_ne_nil hw
      rcases eq_or_ne q 0 with rfl | _ <;> omega
    have htake_ne : w.take g ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_take_of_le hwg]; exact hg)
    have hp := congrFun (periodicWord_replicate_flatten (u := w.take g) hq_pos) i
    rw [periodicWord_apply_of_lt hi2, periodicWord_apply_of_ne_nil htake_ne] at hp
    rw [hp, List.getElem_take, h1]
    congr 1
    rw [List.length_take_of_le hwg]
  have hmain : ∀ {a b : List (Fin 2)}, a ≠ [] → b ≠ [] →
      (∀ k ≥ 2, ∀ w : List (Fin 2), a ≠ (List.replicate k w).flatten) →
      (∀ k ≥ 2, ∀ w : List (Fin 2), b ≠ (List.replicate k w).flatten) →
      (∀ u₁ u₂ : List (Fin 2), a = u₁ ++ u₂ → b ≠ u₂ ++ u₁) →
      ∀ k : ℕ, shift k (periodicWord a) ≠ periodicWord b := by
    intro a b ha hb ha_p hb_p hnc k hsh
    have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha
    have hb_pos : 0 < b.length := List.length_pos_of_ne_nil hb
    let r := k % a.length
    have hr_lt : r < a.length := Nat.mod_lt k ha_pos
    let u₁ := a.take r
    let u₂ := a.drop r
    have ha_split : a = u₁ ++ u₂ := (List.take_append_drop r a).symm
    have hsh_mod : shift k (periodicWord a) = shift r (periodicWord a) := by
      conv_lhs => rw [← Nat.div_add_mod' k a.length, shift_add, shift_mul_length_periodicWord]
    have hrot : shift r (periodicWord a) = periodicWord (u₂ ++ u₁) := by
      have hu₁_len : u₁.length = r := List.length_take_of_le hr_lt.le
      have h1 : shift u₁.length (periodicWord (u₁ ++ u₂)) = periodicWord (u₂ ++ u₁) := by
        have hne_rot : u₂ ++ u₁ ≠ [] :=
          List.ne_nil_of_length_pos (by simp [u₁, u₂]; omega)
        symm
        rw [periodicWord_eq_iff_prependWord_eq hne_rot]
        have hp : prefixList (periodicWord (u₁ ++ u₂)) u₁.length = u₁ :=
          List.ext_getElem (by simp) fun j _ hj2 ↦ by
            rw [getElem_prefixList, periodicWord_apply_of_lt (by simp; omega),
              List.getElem_append_left hj2]
        have htail : prependWord u₁ (shift u₁.length (periodicWord (u₁ ++ u₂))) =
            periodicWord (u₁ ++ u₂) := by
          have hps := prependWord_prefixList_shift (periodicWord (u₁ ++ u₂)) u₁.length
          rwa [hp] at hps
        have heq_p : prependWord u₁ (prependWord (u₂ ++ u₁)
            (shift u₁.length (periodicWord (u₁ ++ u₂)))) =
            prependWord u₁ (shift u₁.length (periodicWord (u₁ ++ u₂))) := by
          rw [← prependWord_append, ← List.append_assoc, prependWord_append, htail,
            prependWord_periodicWord]
        simpa only [shift_length_prependWord] using congrArg (shift u₁.length) heq_p
      simpa [← ha_split, hu₁_len] using h1
    have hper_eq : periodicWord (u₂ ++ u₁) = periodicWord b :=
      hrot.symm.trans (hsh_mod.symm.trans hsh)
    set g := Nat.gcd a.length b.length
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ ha_pos
    have hper_a : ∀ i, periodicWord a (i + a.length) = periodicWord a i := fun i ↦ by
      have := congrFun (shift_length_periodicWord a) i
      simpa [shift_apply, Nat.add_comm] using this
    have hper_b : ∀ i, periodicWord b (i + b.length) = periodicWord b i := fun i ↦ by
      have := congrFun (shift_length_periodicWord b) i
      simpa [shift_apply, Nat.add_comm] using this
    have hper_ab_b : ∀ i, periodicWord b (i + a.length) = periodicWord b i := fun i ↦ by
      rw [← hper_eq, ← hrot, shift_apply, shift_apply, show r + (i + a.length) = r + i + a.length
        by omega, hper_a]
    have hper_g_b : ∀ i, periodicWord b (i + g) = periodicWord b i :=
      hper_gcd ha_pos hb_pos hper_ab_b hper_b
    have hper_g_a : ∀ i, periodicWord a (i + g) = periodicWord a i := by
      have hper_ab_a : ∀ i, periodicWord a (i + b.length) = periodicWord a i := fun i ↦ by
        have hlen_u₂ : u₂.length + r = a.length := by simp [u₂]; omega
        have h1 := hper_b (u₂.length + i)
        have h2 : ∀ t, periodicWord b t = periodicWord a (r + t) := fun t ↦ by
          rw [← hper_eq, ← hrot, shift_apply]
        rw [h2, h2] at h1
        have hidx1 : r + (u₂.length + i + b.length) = i + b.length + a.length := by omega
        have hidx2 : r + (u₂.length + i) = i + a.length := by omega
        rw [hidx1, hper_a, hidx2, hper_a] at h1
        exact h1
      exact hper_gcd ha_pos hb_pos hper_a hper_ab_a
    have hb_rep := hrep_of_period hb hg_pos (Nat.gcd_dvd_right _ _) hper_g_b
    have ha_rep := hrep_of_period ha hg_pos (Nat.gcd_dvd_left _ _) hper_g_a
    have hb_q1 : b.length / g = 1 := by
      have hpos_q : 1 ≤ b.length / g :=
        Nat.div_pos (Nat.le_of_dvd hb_pos (Nat.gcd_dvd_right _ _)) hg_pos
      rcases eq_or_lt_of_le hpos_q with h1 | h2
      · exact h1.symm
      · exact (hb_p (b.length / g) h2 _ hb_rep).elim
    have ha_q1 : a.length / g = 1 := by
      have hpos_q : 1 ≤ a.length / g :=
        Nat.div_pos (Nat.le_of_dvd ha_pos (Nat.gcd_dvd_left _ _)) hg_pos
      rcases eq_or_lt_of_le hpos_q with h1 | h2
      · exact h1.symm
      · exact (ha_p (a.length / g) h2 _ ha_rep).elim
    have hb_len : b.length = g := by
      have h := Nat.div_mul_cancel (Nat.gcd_dvd_right a.length b.length)
      rw [hb_q1, one_mul] at h
      exact h.symm
    have ha_len : a.length = g := by
      have h := Nat.div_mul_cancel (Nat.gcd_dvd_left a.length b.length)
      rw [ha_q1, one_mul] at h
      exact h.symm
    have hrot_len : (u₂ ++ u₁).length = b.length := by simp [u₁, u₂, ha_len, hb_len]; omega
    have hb_eq_rot : b = u₂ ++ u₁ := by
      have hp1 : prefixList (periodicWord (u₂ ++ u₁)) (u₂ ++ u₁).length = u₂ ++ u₁ :=
        prefixList_periodicWord_length
      have hp2 : prefixList (periodicWord b) b.length = b := prefixList_periodicWord_length
      rw [← hp2, ← hper_eq, ← hrot_len, hp1]
    exact hnc u₁ u₂ ha_split hb_eq_rot
  exact ⟨hmain hu hv hu_prim hv_prim hno_conj,
    hmain hv hu hv_prim hu_prim fun v₁ v₂ hv_eq hu_eq ↦ hno_conj v₂ v₁ hu_eq hv_eq⟩

/-- **Cross-overlap block substitution for primitive periodic pairs**:
let $u \in 01\{0,1\}^*$ and $v \in 10\{0,1\}^*$ be primitive words sharing no conjugate split
$u = u_1 u_2, v = u_2 u_1$ such that $(u^\infty, v^\infty) \in W$. Then there exist
$1 \le n \le |v|$ and $1 \le m \le |u|$ and a binary order-preserving substitution $\psi$ with
$\psi(0) = \mathrm{prefixList}\; u^\infty\; n$ and $\psi(1) = \mathrm{prefixList}\; v^\infty\; m$
such that $\mathrm{range}\; \psi.\mathrm{evalSeq} \subseteq \Omega_{u^\infty, v^\infty}$. -/
theorem exists_cross_overlap_subst_of_no_conj_split {u v : List (Fin 2)}
    (hu01 : ∃ t, u = 0 :: 1 :: t) (hv10 : ∃ t, v = 1 :: 0 :: t)
    (hW : (periodicWord u, periodicWord v) ∈ admissiblePairs)
    (hu_prim : ∀ k ≥ 2, ∀ w : List (Fin 2), u ≠ (List.replicate k w).flatten)
    (hv_prim : ∀ k ≥ 2, ∀ w : List (Fin 2), v ≠ (List.replicate k w).flatten)
    (hno_conj : ∀ u₁ u₂ : List (Fin 2), u = u₁ ++ u₂ → v ≠ u₂ ++ u₁) :
    ∃ (n m : ℕ) (ψ : BinSubst),
      1 ≤ n ∧ n ≤ v.length ∧ 1 ≤ m ∧ m ≤ u.length ∧
      ψ.w0 = prefixList (periodicWord u) n ∧
      ψ.w1 = prefixList (periodicWord v) m ∧
      (∃ kv : ℕ, ψ.w0 = prefixList (shift kv (periodicWord v)) n) ∧
      (∃ ku : ℕ, ψ.w1 = prefixList (shift ku (periodicWord u)) m) ∧
      range ψ.evalSeq ⊆ holeShift (periodicWord u) (periodicWord v) := by
  have hu_ne : u ≠ [] := by obtain ⟨t, rfl⟩ := hu01; simp
  have hv_ne : v ≠ [] := by obtain ⟨t, rfl⟩ := hv10; simp
  have hu_len2 : 2 ≤ u.length := by obtain ⟨t, rfl⟩ := hu01; simp
  have hv_len2 : 2 ≤ v.length := by obtain ⟨t, rfl⟩ := hv10; simp
  obtain ⟨hsh_uv, hsh_vu⟩ :=
    shift_periodicWord_ne_of_not_replicate_of_not_conj hu_ne hv_ne hu_prim hv_prim hno_conj
  set a := periodicWord u
  set b := periodicWord v
  obtain ⟨ha0, hb0, ha_mem, hb_mem⟩ := mem_admissiblePairs_iff.mp hW
  have ha1 : a 1 = 1 := by
    obtain ⟨t, rfl⟩ := hu01
    exact periodicWord_apply_of_lt (by simp : 1 < (0 :: 1 :: t : List (Fin 2)).length)
  have hb1 : b 1 = 0 := by
    obtain ⟨t, rfl⟩ := hv10
    exact periodicWord_apply_of_lt (by simp : 1 < (1 :: 0 :: t : List (Fin 2)).length)
  -- For each `k ∈ Ico 1 u.length`, `shift k a ≠ b`, so there is a first mismatch `d_u(k) ≥ 0`
  -- between `shift k a` and `b`. At `k = 1`, `a 1 = 1 = b 0`, so `d_u(1) ≥ 1`!
  have hex_du : ∀ k ∈ Finset.Ico 1 u.length, ∃ d : ℕ,
      (∀ s < d, shift k a s = b s) ∧ shift k a d ≠ b d := by
    intro k _
    have hnot : ¬ ∀ s : ℕ, shift k a s = b s := fun hall ↦ hsh_uv k (funext hall)
    push Not at hnot
    classical
    exact ⟨Nat.find hnot, fun s hs ↦ of_not_not (Nat.find_min hnot hs), Nat.find_spec hnot⟩
  have hex_dv : ∀ k ∈ Finset.Ico 1 v.length, ∃ d : ℕ,
      (∀ s < d, shift k b s = a s) ∧ shift k b d ≠ a d := by
    intro k _
    have hnot : ¬ ∀ s : ℕ, shift k b s = a s := fun hall ↦ hsh_vu k (funext hall)
    push Not at hnot
    classical
    exact ⟨Nat.find hnot, fun s hs ↦ of_not_not (Nat.find_min hnot hs), Nat.find_spec hnot⟩
  classical
  choose du hdu using hex_du
  choose dv hdv using hex_dv
  have h1_u : 1 ∈ Finset.Ico 1 u.length := Finset.mem_Ico.mpr ⟨le_rfl, hu_len2⟩
  have h1_v : 1 ∈ Finset.Ico 1 v.length := Finset.mem_Ico.mpr ⟨le_rfl, hv_len2⟩
  let Su := (Finset.Ico 1 u.length).attach
  let Sv := (Finset.Ico 1 v.length).attach
  have hSu_ne : Su.Nonempty := ⟨⟨1, h1_u⟩, Finset.mem_attach _ _⟩
  have hSv_ne : Sv.Nonempty := ⟨⟨1, h1_v⟩, Finset.mem_attach _ _⟩
  obtain ⟨⟨ku₀, hku₀⟩, _, hmax_u⟩ := Su.exists_max_image (fun x ↦ du x.1 x.2) hSu_ne
  obtain ⟨⟨kv₀, hkv₀⟩, _, hmax_v⟩ := Sv.exists_max_image (fun x ↦ dv x.1 x.2) hSv_ne
  set m := du ku₀ hku₀
  set n := dv kv₀ hkv₀
  have hm_pos : 1 ≤ m := by
    have hge : du 1 h1_u ≤ m := hmax_u ⟨1, h1_u⟩ (Finset.mem_attach _ _)
    have hne0 : du 1 h1_u ≠ 0 := fun h0 ↦ by
      have hspec := (hdu 1 h1_u).2
      rw [h0, shift_apply, add_zero, ha1, hb0] at hspec; exact hspec rfl
    exact Nat.pos_of_ne_zero (by omega)
  have hn_pos : 1 ≤ n := by
    have hge : dv 1 h1_v ≤ n := hmax_v ⟨1, h1_v⟩ (Finset.mem_attach _ _)
    have hne0 : dv 1 h1_v ≠ 0 := fun h0 ↦ by
      have hspec := (hdv 1 h1_v).2
      rw [h0, shift_apply, add_zero, hb1, ha0] at hspec; exact hspec rfl
    exact Nat.pos_of_ne_zero (by omega)
  have hn_le_v : n ≤ v.length := by
    by_contra! hgt
    have hpre_kv : ∀ s < n, shift kv₀ b s = a s := (hdv kv₀ hkv₀).1
    have hper_b : ∀ i, b (i + v.length) = b i := fun i ↦ by
      have := congrFun (shift_length_periodicWord v) i
      simpa [b, shift_apply, Nat.add_comm] using this
    have ha_v0 : a v.length = 0 := by
      have h1 := hpre_kv v.length hgt
      have h2 := hpre_kv 0 (by omega)
      rw [shift_apply, add_zero] at h2
      rw [shift_apply, hper_b, h2, ha0] at h1
      exact h1.symm
    let w := prefixList a v.length
    have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by simp [w]; omega)
    have hsh_kv_eq : shift kv₀ b = periodicWord w := by
      symm
      rw [periodicWord_eq_iff_prependWord_eq hw_ne]
      have hp : prefixList (shift kv₀ b) v.length = w :=
        List.ext_getElem (by simp [w]) fun j _ hj2 ↦ by
          have hj : j < v.length := by simpa [w] using hj2
          rw [getElem_prefixList, getElem_prefixList, hpre_kv j (hj.trans hgt)]
      have hs : shift v.length (shift kv₀ b) = shift kv₀ b := by
        ext i; rw [shift_apply, shift_apply, shift_apply,
          show kv₀ + (v.length + i) = kv₀ + i + v.length by omega, hper_b]
      have h1 := prependWord_prefixList_shift (shift kv₀ b) v.length
      rwa [hp, hs] at h1
    have hsh_kv0 : b kv₀ = 0 := by
      have h2 := hpre_kv 0 (by omega); rwa [shift_apply, add_zero, ha0] at h2
    have hperw_le_a : toLex (periodicWord w) ≤ toLex a :=
      hsh_kv_eq ▸ ((mem_holeShift_iff_of_zero_one ha0 hb0).mp hb_mem).1 kv₀ hsh_kv0
    have hstep_w : ∀ y : ℕ → Fin 2, toLex (periodicWord w) ≤ toLex y → toLex y ≤ toLex a →
        (∀ s < v.length, y s = a s) ∧ toLex (periodicWord w) ≤ toLex (shift v.length y) ∧
        y v.length = 0 := by
      intro y hy1 hy2
      have hpre_y : ∀ s < v.length, y s = a s := fun s hs ↦ by
        have h := prefix_eq_of_toLex_le_of_prefix_eq (n := v.length) hy1 hy2 fun t ht ↦ by
          rw [periodicWord_apply_of_lt (by simp [w]; omega), getElem_prefixList]
        exact (h s hs).trans
          (by rw [periodicWord_apply_of_lt (by simp [w]; omega), getElem_prefixList])
      have hy_pref : prefixList y v.length = w :=
        List.ext_getElem (by simp [w]) fun s _ hs2 ↦ by
          rw [getElem_prefixList, getElem_prefixList, hpre_y s (by simpa [w] using hs2)]
      have hsh_ge : toLex (periodicWord w) ≤ toLex (shift v.length y) := by
        conv_lhs at hy1 => rw [← prependWord_periodicWord w]
        conv_rhs at hy1 => rw [← prependWord_prefixList_shift y v.length, hy_pref]
        exact (toLex_prependWord_le_iff w).mp hy1
      have hyv_le : y v.length ≤ a v.length := Pi.apply_le_of_toLex hy2 hpre_y
      rw [ha_v0] at hyv_le
      exact ⟨hpre_y, hsh_ge, le_antisymm hyv_le (fin2_zero_le _)⟩
    have hiter : ∀ q : ℕ, toLex (periodicWord w) ≤ toLex (shift (q * v.length) a) ∧
        toLex (shift (q * v.length) a) ≤ toLex a ∧
        ∀ s < v.length, shift (q * v.length) a s = a s := by
      intro q
      induction q with
      | zero => simp [hperw_le_a]
      | succ q ih =>
        have hst := hstep_w (shift (q * v.length) a) ih.1 ih.2.1
        have hsh_eq : shift v.length (shift (q * v.length) a) = shift ((q + 1) * v.length) a := by
          rw [← shift_add, Nat.succ_mul, Nat.add_comm]
        have ha_qv0 : a ((q + 1) * v.length) = 0 := by
          have := hst.2.2; rwa [shift_apply, ← Nat.succ_mul] at this
        have hle_a : toLex (shift ((q + 1) * v.length) a) ≤ toLex a :=
          ((mem_holeShift_iff_of_zero_one ha0 hb0).mp ha_mem).1 _ ha_qv0
        have hge_w : toLex (periodicWord w) ≤ toLex (shift ((q + 1) * v.length) a) :=
          hsh_eq ▸ hst.2.1
        exact ⟨hge_w, hle_a, (hstep_w _ hge_w hle_a).1⟩
    have ha_eq_perw : a = periodicWord w := by
      ext i
      have h1 := (hiter (i / v.length)).2.2 (i % v.length) (Nat.mod_lt i (by omega))
      rw [shift_apply, Nat.div_add_mod' i v.length] at h1
      rw [h1, periodicWord_apply_of_ne_nil hw_ne]; simp [w]
    exact hsh_vu kv₀ (hsh_kv_eq.trans ha_eq_perw.symm)
  have hm_le_u : m ≤ u.length := by
    by_contra! hgt
    have hpre_ku : ∀ s < m, shift ku₀ a s = b s := (hdu ku₀ hku₀).1
    have hper_a : ∀ i, a (i + u.length) = a i := fun i ↦ by
      have := congrFun (shift_length_periodicWord u) i
      simpa [a, shift_apply, Nat.add_comm] using this
    have hb_u1 : b u.length = 1 := by
      have h1 := hpre_ku u.length hgt
      have h2 := hpre_ku 0 (by omega)
      rw [shift_apply, add_zero] at h2
      rw [shift_apply, hper_a, h2, hb0] at h1
      exact h1.symm
    let w := prefixList b u.length
    have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by simp [w]; omega)
    have hsh_ku_eq : shift ku₀ a = periodicWord w := by
      symm
      rw [periodicWord_eq_iff_prependWord_eq hw_ne]
      have hp : prefixList (shift ku₀ a) u.length = w :=
        List.ext_getElem (by simp [w]) fun j _ hj2 ↦ by
          have hj : j < u.length := by simpa [w] using hj2
          rw [getElem_prefixList, getElem_prefixList, hpre_ku j (hj.trans hgt)]
      have hs : shift u.length (shift ku₀ a) = shift ku₀ a := by
        ext i; rw [shift_apply, shift_apply, shift_apply,
          show ku₀ + (u.length + i) = ku₀ + i + u.length by omega, hper_a]
      have h1 := prependWord_prefixList_shift (shift ku₀ a) u.length
      rwa [hp, hs] at h1
    have hsh_ku1 : a ku₀ = 1 := by
      have h2 := hpre_ku 0 (by omega); rwa [shift_apply, add_zero, hb0] at h2
    have hb_le_perw : toLex b ≤ toLex (periodicWord w) :=
      hsh_ku_eq ▸ ((mem_holeShift_iff_of_zero_one ha0 hb0).mp ha_mem).2 ku₀ hsh_ku1
    have hstep_w : ∀ y : ℕ → Fin 2, toLex b ≤ toLex y → toLex y ≤ toLex (periodicWord w) →
        (∀ s < u.length, y s = b s) ∧ toLex (shift u.length y) ≤ toLex (periodicWord w) ∧
        y u.length = 1 := by
      intro y hy1 hy2
      have hpre_y : ∀ s < u.length, y s = b s := fun s hs ↦ by
        have h := prefix_eq_of_toLex_le_of_prefix_eq (n := u.length) hy1 hy2 fun t ht ↦ by
          rw [periodicWord_apply_of_lt (by simp [w]; omega), getElem_prefixList]
        exact h s hs
      have hy_pref : prefixList y u.length = w :=
        List.ext_getElem (by simp [w]) fun s _ hs2 ↦ by
          rw [getElem_prefixList, getElem_prefixList, hpre_y s (by simpa [w] using hs2)]
      have hsh_le : toLex (shift u.length y) ≤ toLex (periodicWord w) := by
        conv_lhs at hy2 => rw [← prependWord_prefixList_shift y u.length, hy_pref]
        conv_rhs at hy2 => rw [← prependWord_periodicWord w]
        exact (toLex_prependWord_le_iff w).mp hy2
      have hyu_ge : b u.length ≤ y u.length :=
        Pi.apply_le_of_toLex hy1 fun s hs ↦ (hpre_y s hs).symm
      rw [hb_u1] at hyu_ge
      exact ⟨hpre_y, hsh_le, le_antisymm (fin2_le_one _) hyu_ge⟩
    have hiter : ∀ q : ℕ, toLex b ≤ toLex (shift (q * u.length) b) ∧
        toLex (shift (q * u.length) b) ≤ toLex (periodicWord w) ∧
        ∀ s < u.length, shift (q * u.length) b s = b s := by
      intro q
      induction q with
      | zero => simp [hb_le_perw]
      | succ q ih =>
        have hst := hstep_w (shift (q * u.length) b) ih.1 ih.2.1
        have hsh_eq : shift u.length (shift (q * u.length) b) = shift ((q + 1) * u.length) b := by
          rw [← shift_add, Nat.succ_mul, Nat.add_comm]
        have hb_qu1 : b ((q + 1) * u.length) = 1 := by
          have := hst.2.2; rwa [shift_apply, ← Nat.succ_mul] at this
        have hge_b : toLex b ≤ toLex (shift ((q + 1) * u.length) b) :=
          ((mem_holeShift_iff_of_zero_one ha0 hb0).mp hb_mem).2 _ hb_qu1
        have hle_w : toLex (shift ((q + 1) * u.length) b) ≤ toLex (periodicWord w) :=
          hsh_eq ▸ hst.2.1
        exact ⟨hge_b, hle_w, (hstep_w _ hge_b hle_w).1⟩
    have hb_eq_perw : b = periodicWord w := by
      ext i
      have h1 := (hiter (i / u.length)).2.2 (i % u.length) (Nat.mod_lt i (by omega))
      rw [shift_apply, Nat.div_add_mod' i u.length] at h1
      rw [h1, periodicWord_apply_of_ne_nil hw_ne]; simp [w]
    exact hsh_uv ku₀ (hsh_ku_eq.trans hb_eq_perw.symm)
  let ψ : BinSubst :=
    { w0 := prefixList a n
      w1 := prefixList b m
      hw0 := ha0 ▸ prefixList_exists_cons hn_pos
      hw1 := hb0 ▸ prefixList_exists_cons hm_pos }
  refine ⟨n, m, ψ, hn_pos, hn_le_v, hm_pos, hm_le_u, rfl, rfl,
    ⟨kv₀, List.ext_getElem (by simp [ψ]) fun s _ hs2 ↦ by
      simpa [ψ, getElem_prefixList] using ((hdv kv₀ hkv₀).1 s (by simpa using hs2)).symm⟩,
    ⟨ku₀, List.ext_getElem (by simp [ψ]) fun s _ hs2 ↦ by
      simpa [ψ, getElem_prefixList] using ((hdu ku₀ hku₀).1 s (by simpa using hs2)).symm⟩, ?_⟩
  have hkv_zero : b kv₀ = 0 := by
    have h0 := (hdv kv₀ hkv₀).1 0 (by omega); rwa [shift_apply, add_zero, ha0] at h0
  have han_one_and_b : shift kv₀ b n = 0 ∧ a n = 1 :=
    fin2_lt_iff.mp (lt_of_le_of_ne
      (Pi.apply_le_of_toLex (((mem_holeShift_iff_of_zero_one ha0 hb0).mp hb_mem).1 kv₀ hkv_zero)
        (hdv kv₀ hkv₀).1) (hdv kv₀ hkv₀).2)
  have hku_one : a ku₀ = 1 := by
    have h0 := (hdu ku₀ hku₀).1 0 (by omega); rwa [shift_apply, add_zero, hb0] at h0
  have hbm_zero_and_a : b m = 0 ∧ shift ku₀ a m = 1 :=
    fin2_lt_iff.mp (lt_of_le_of_ne
      (Pi.apply_le_of_toLex (((mem_holeShift_iff_of_zero_one ha0 hb0).mp ha_mem).2 ku₀ hku_one)
        fun s hs ↦ ((hdu ku₀ hku₀).1 s hs).symm) (hdu ku₀ hku₀).2.symm)
  have hlem1 : ∀ p : ℕ, a p = 1 → ∀ c : ℕ → Fin 2, toLex (ψ.evalSeq c) ≤ toLex (shift p a) := by
    have hno : ∀ t p : ℕ, a p = 1 → ∀ c : ℕ → Fin 2,
        ¬ ((∀ s < t, shift p a s = ψ.evalSeq c s) ∧ shift p a t < ψ.evalSeq c t) := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro p hap1 c ⟨ht_pre, ht_lt⟩
        rcases fin2_eq_zero_or_one (c 0) with hc0 | hc1
        · have hev0 : ψ.evalSeq c 0 = 0 := by
            conv_lhs => rw [← prependWord_prefixList_shift c 1, ψ.evalSeq_prependWord]
            rw [show prefixList c 1 = [0] by simp [prefixList_succ, hc0],
              BinSubst.evalWord_singleton, BinSubst.word_zero,
              prependWord_apply_of_lt (by simp [ψ]; omega), getElem_prefixList]
            exact ha0
          rcases eq_or_ne t 0 with rfl | ht0
          · rw [shift_apply, add_zero, hap1, hev0] at ht_lt; exact absurd ht_lt (by decide)
          · have h0 := ht_pre 0 (by omega)
            rw [shift_apply, add_zero, hap1, hev0] at h0; exact one_ne_zero h0
        · have hev_sp : ψ.evalSeq c = prependWord (prefixList b m) (ψ.evalSeq (shift 1 c)) := by
            conv_lhs => rw [← prependWord_prefixList_shift c 1, ψ.evalSeq_prependWord]
            rw [show prefixList c 1 = [1] by simp [prefixList_succ, hc1],
              BinSubst.evalWord_singleton, BinSubst.word_one]
          let r := p % u.length
          have hsh_rp : shift r a = shift p a := by
            conv_rhs => rw [← Nat.div_add_mod' p u.length, shift_add,
              shift_mul_length_periodicWord u (p / u.length)]
          have har1 : a r = 1 := by simpa [shift_apply, hap1] using congrFun hsh_rp 0
          have hr_mem : r ∈ Finset.Ico 1 u.length := Finset.mem_Ico.mpr
            ⟨by rcases eq_or_ne r 0 with hr0 | _
                · rw [hr0, ha0] at har1; exact (zero_ne_one har1).elim
                · omega, Nat.mod_lt p (by omega)⟩
          let d := du r hr_mem
          have hd_le_m : d ≤ m := hmax_u ⟨r, hr_mem⟩ (Finset.mem_attach _ _)
          have hd_pre : ∀ s < d, shift p a s = b s := fun s hs ↦ hsh_rp ▸ (hdu r hr_mem).1 s hs
          have hb_le_shp : toLex b ≤ toLex (shift p a) :=
            ((mem_holeShift_iff_of_zero_one ha0 hb0).mp ha_mem).2 p hap1
          have hd_lt_b : b d < shift p a d := by
            refine lt_of_le_of_ne (Pi.apply_le_of_toLex hb_le_shp fun s hs ↦ (hd_pre s hs).symm) ?_
            rw [← hsh_rp]; exact (hdu r hr_mem).2.symm
          obtain ⟨hbd0, hpad1⟩ := fin2_lt_iff.mp hd_lt_b
          rcases lt_or_eq_of_le hd_le_m with hd_lt_m | hd_eq_m
          · have hev_d : ψ.evalSeq c d = 0 := by
              rw [hev_sp, prependWord_apply_of_lt (by simp; omega), getElem_prefixList, hbd0]
            rcases lt_trichotomy t d with htd | rfl | hdt
            · have hev_t : ψ.evalSeq c t = shift p a t := by
                rw [hev_sp, prependWord_apply_of_lt (by simp; omega), getElem_prefixList,
                  ← hd_pre t htd]
              rw [hev_t] at ht_lt; exact (lt_irrefl _ ht_lt).elim
            · rw [hpad1, hev_d] at ht_lt; exact absurd ht_lt (by decide)
            · have h1 := ht_pre d hdt; rw [hpad1, hev_d] at h1; exact one_ne_zero h1
          · rcases lt_or_ge t m with htm | hmt
            · have hev_t : ψ.evalSeq c t = shift p a t := by
                rw [hev_sp, prependWord_apply_of_lt (by simp; omega), getElem_prefixList,
                  ← hd_pre t (by omega)]
              rw [hev_t] at ht_lt; exact (lt_irrefl _ ht_lt).elim
            · have hpam1 : shift p a m = 1 := hd_eq_m ▸ hpad1
              rcases eq_or_lt_of_le hmt with rfl | _
              · rw [hpam1] at ht_lt; exact (not_lt_of_ge (fin2_le_one _) ht_lt).elim
              · refine ih (t - m) (by omega) (p + m) (by simpa [shift_apply] using hpam1)
                  (shift 1 c) ⟨fun s hs ↦ ?_, ?_⟩
                · have h1 := ht_pre (m + s) (by omega)
                  rw [hev_sp, prependWord_apply_of_le (by rw [length_prefixList]; omega),
                    length_prefixList, Nat.add_sub_cancel_left] at h1
                  simpa [shift_apply, Nat.add_assoc] using h1
                · have h1 := ht_lt
                  rw [hev_sp, prependWord_apply_of_le (by rw [length_prefixList]; omega),
                    length_prefixList] at h1
                  simpa [shift_apply, show p + m + (t - m) = p + t by omega] using h1
    intro p hap1 c; by_contra! hlt
    obtain ⟨t, ht_pre, ht_lt⟩ : ∃ t, (∀ s < t, shift p a s = ψ.evalSeq c s) ∧
        shift p a t < ψ.evalSeq c t := hlt
    exact hno t p hap1 c ⟨ht_pre, ht_lt⟩
  have hlem2 : ∀ q : ℕ, b q = 0 → ∀ c : ℕ → Fin 2, toLex (shift q b) ≤ toLex (ψ.evalSeq c) := by
    have hno : ∀ t q : ℕ, b q = 0 → ∀ c : ℕ → Fin 2,
        ¬ ((∀ s < t, ψ.evalSeq c s = shift q b s) ∧ ψ.evalSeq c t < shift q b t) := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro q hbq0 c ⟨ht_pre, ht_lt⟩
        rcases fin2_eq_zero_or_one (c 0) with hc0 | hc1
        · have hev_sp : ψ.evalSeq c = prependWord (prefixList a n) (ψ.evalSeq (shift 1 c)) := by
            conv_lhs => rw [← prependWord_prefixList_shift c 1, ψ.evalSeq_prependWord]
            rw [show prefixList c 1 = [0] by simp [prefixList_succ, hc0],
              BinSubst.evalWord_singleton, BinSubst.word_zero]
          let r := q % v.length
          have hsh_rq : shift r b = shift q b := by
            conv_rhs => rw [← Nat.div_add_mod' q v.length, shift_add,
              shift_mul_length_periodicWord v (q / v.length)]
          have hbr0 : b r = 0 := by simpa [shift_apply, hbq0] using congrFun hsh_rq 0
          have hr_mem : r ∈ Finset.Ico 1 v.length := Finset.mem_Ico.mpr
            ⟨by rcases eq_or_ne r 0 with hr0 | _
                · rw [hr0, hb0] at hbr0; exact (one_ne_zero hbr0).elim
                · omega, Nat.mod_lt q (by omega)⟩
          let d := dv r hr_mem
          have hd_le_n : d ≤ n := hmax_v ⟨r, hr_mem⟩ (Finset.mem_attach _ _)
          have hd_pre : ∀ s < d, shift q b s = a s := fun s hs ↦ hsh_rq ▸ (hdv r hr_mem).1 s hs
          have hshq_le_a : toLex (shift q b) ≤ toLex a :=
            ((mem_holeShift_iff_of_zero_one ha0 hb0).mp hb_mem).1 q hbq0
          have hd_lt_a : shift q b d < a d := by
            refine lt_of_le_of_ne (Pi.apply_le_of_toLex hshq_le_a hd_pre) ?_
            rw [← hsh_rq]; exact (hdv r hr_mem).2
          obtain ⟨hqbd0, had1⟩ := fin2_lt_iff.mp hd_lt_a
          rcases lt_or_eq_of_le hd_le_n with hd_lt_n | hd_eq_n
          · have hev_d : ψ.evalSeq c d = 1 := by
              rw [hev_sp, prependWord_apply_of_lt (by simp; omega), getElem_prefixList, had1]
            rcases lt_trichotomy t d with htd | rfl | hdt
            · have hev_t : ψ.evalSeq c t = shift q b t := by
                rw [hev_sp, prependWord_apply_of_lt (by simp; omega), getElem_prefixList,
                  ← hd_pre t htd]
              rw [hev_t] at ht_lt; exact (lt_irrefl _ ht_lt).elim
            · rw [hqbd0, hev_d] at ht_lt; exact absurd ht_lt (by decide)
            · have h1 := ht_pre d hdt; rw [hqbd0, hev_d] at h1; exact one_ne_zero h1
          · rcases lt_or_ge t n with htn | hnt
            · have hev_t : ψ.evalSeq c t = shift q b t := by
                rw [hev_sp, prependWord_apply_of_lt (by simp; omega), getElem_prefixList,
                  ← hd_pre t (by omega)]
              rw [hev_t] at ht_lt; exact (lt_irrefl _ ht_lt).elim
            · have hqbn0 : shift q b n = 0 := hd_eq_n ▸ hqbd0
              rcases eq_or_lt_of_le hnt with rfl | _
              · rw [hqbn0] at ht_lt; exact (not_lt_of_ge (fin2_zero_le _) ht_lt).elim
              · refine ih (t - n) (by omega) (q + n) (by simpa [shift_apply] using hqbn0)
                  (shift 1 c) ⟨fun s hs ↦ ?_, ?_⟩
                · have h1 := ht_pre (n + s) (by omega)
                  rw [hev_sp, prependWord_apply_of_le (by rw [length_prefixList]; omega),
                    length_prefixList, Nat.add_sub_cancel_left] at h1
                  simpa [shift_apply, Nat.add_assoc] using h1
                · have h1 := ht_lt
                  rw [hev_sp, prependWord_apply_of_le (by rw [length_prefixList]; omega),
                    length_prefixList] at h1
                  simpa [shift_apply, show q + n + (t - n) = q + t by omega] using h1
        · have hev1 : ψ.evalSeq c 0 = 1 := by
            conv_lhs => rw [← prependWord_prefixList_shift c 1, ψ.evalSeq_prependWord]
            rw [show prefixList c 1 = [1] by simp [prefixList_succ, hc1],
              BinSubst.evalWord_singleton, BinSubst.word_one,
              prependWord_apply_of_lt (by simp [ψ]; omega), getElem_prefixList]
            exact hb0
          rcases eq_or_ne t 0 with rfl | ht0
          · rw [shift_apply, add_zero, hbq0, hev1] at ht_lt; exact absurd ht_lt (by decide)
          · have h0 := ht_pre 0 (by omega)
            rw [shift_apply, add_zero, hbq0, hev1] at h0; exact one_ne_zero h0
    intro q hbq0 c; by_contra! hlt
    obtain ⟨t, ht_pre, ht_lt⟩ : ∃ t, (∀ s < t, ψ.evalSeq c s = shift q b s) ∧
        ψ.evalSeq c t < shift q b t := hlt
    exact hno t q hbq0 c ⟨ht_pre, ht_lt⟩
  have hshift_decomp : ∀ r : ℕ, ∀ c : ℕ → Fin 2,
      (∃ i < n, ∃ c' : ℕ → Fin 2,
        shift r (ψ.evalSeq c) = prependWord (prefixList (shift i a) (n - i)) (ψ.evalSeq c')) ∨
      (∃ j < m, ∃ c' : ℕ → Fin 2,
        shift r (ψ.evalSeq c) = prependWord (prefixList (shift j b) (m - j)) (ψ.evalSeq c')) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro c
      rcases fin2_eq_zero_or_one (c 0) with hc0 | hc1
      · have hev_sp : ψ.evalSeq c = prependWord (prefixList a n) (ψ.evalSeq (shift 1 c)) := by
          conv_lhs => rw [← prependWord_prefixList_shift c 1, ψ.evalSeq_prependWord]
          rw [show prefixList c 1 = [0] by simp [prefixList_succ, hc0],
            BinSubst.evalWord_singleton, BinSubst.word_zero]
        rcases lt_or_ge r n with hrn | hrn
        · refine .inl ⟨r, hrn, shift 1 c, ?_⟩
          rw [hev_sp, shift_prependWord_of_lt (by simpa using hrn)]; congr 1
          have hsp := prefixList_add a r (n - r); rw [Nat.add_sub_of_le hrn.le] at hsp; simp [hsp]
        · rw [hev_sp, shift_prependWord_of_le (by simpa using hrn), length_prefixList]
          exact ih (r - n) (by omega) (shift 1 c)
      · have hev_sp : ψ.evalSeq c = prependWord (prefixList b m) (ψ.evalSeq (shift 1 c)) := by
          conv_lhs => rw [← prependWord_prefixList_shift c 1, ψ.evalSeq_prependWord]
          rw [show prefixList c 1 = [1] by simp [prefixList_succ, hc1],
            BinSubst.evalWord_singleton, BinSubst.word_one]
        rcases lt_or_ge r m with hrm | hrm
        · refine .inr ⟨r, hrm, shift 1 c, ?_⟩
          rw [hev_sp, shift_prependWord_of_lt (by simpa using hrm)]; congr 1
          have hsp := prefixList_add b r (m - r); rw [Nat.add_sub_of_le hrm.le] at hsp; simp [hsp]
        · rw [hev_sp, shift_prependWord_of_le (by simpa using hrm), length_prefixList]
          exact ih (r - m) (by omega) (shift 1 c)
  have hbound_le_a : ∀ (x : ℕ → Fin 2) (w_src : ℕ → Fin 2) (L : ℕ) (c' : ℕ → Fin 2),
      toLex x ≤ toLex a → (∀ s < L, x s = w_src s) → x L = 1 →
      toLex (prependWord (prefixList w_src L) (ψ.evalSeq c')) ≤ toLex a := by
    intro x w_src L c' hx_le hmatch hxL1
    by_cases hpre : ∀ s < L, x s = a s
    · have hpref : prefixList w_src L = prefixList a L :=
        List.ext_getElem (by simp) fun s _ hs2 ↦ by
          have hs_lt : s < L := by simpa using hs2
          rw [getElem_prefixList, getElem_prefixList, ← hmatch s hs_lt, hpre s hs_lt]
      have haL1 : a L = 1 :=
        le_antisymm (fin2_le_one _) (hxL1 ▸ Pi.apply_le_of_toLex hx_le hpre)
      rw [hpref]; conv_rhs => rw [← prependWord_prefixList_shift a L]
      exact (toLex_prependWord_le_iff _).mpr (hlem1 L haL1 c')
    · push Not at hpre; classical
      let s₀ := Nat.find hpre
      obtain ⟨hs₀_lt, hs₀_ne⟩ := Nat.find_spec hpre
      have hs₀_pre : ∀ s < s₀, x s = a s := fun s hs ↦ by
        by_contra hne; exact Nat.find_min hpre hs ⟨hs.trans hs₀_lt, hne⟩
      have hs₀_lt_a : x s₀ < a s₀ := lt_of_le_of_ne (Pi.apply_le_of_toLex hx_le hs₀_pre) hs₀_ne
      exact (toLex_lt_of_prefix_eq (k := s₀) (fun s hs ↦ by
        rw [prependWord_apply_of_lt (by simp; omega), getElem_prefixList,
          ← hmatch s (hs.trans hs₀_lt)]
        exact hs₀_pre s hs) (by
        rw [prependWord_apply_of_lt (by simp; omega), getElem_prefixList, ← hmatch s₀ hs₀_lt]
        exact hs₀_lt_a)).le
  have hbound_ge_b : ∀ (x : ℕ → Fin 2) (w_src : ℕ → Fin 2) (L : ℕ) (c' : ℕ → Fin 2),
      toLex b ≤ toLex x → (∀ s < L, x s = w_src s) → x L = 0 →
      toLex b ≤ toLex (prependWord (prefixList w_src L) (ψ.evalSeq c')) := by
    intro x w_src L c' hb_le hmatch hxL0
    by_cases hpre : ∀ s < L, b s = x s
    · have hpref : prefixList w_src L = prefixList b L :=
        List.ext_getElem (by simp) fun s _ hs2 ↦ by
          have hs_lt : s < L := by simpa using hs2
          rw [getElem_prefixList, getElem_prefixList, ← hmatch s hs_lt, (hpre s hs_lt).symm]
      have hbL0 : b L = 0 :=
        le_antisymm (hxL0 ▸ Pi.apply_le_of_toLex hb_le hpre) (fin2_zero_le _)
      rw [hpref]; conv_lhs => rw [← prependWord_prefixList_shift b L]
      exact (toLex_prependWord_le_iff _).mpr (hlem2 L hbL0 c')
    · push Not at hpre; classical
      let s₀ := Nat.find hpre
      obtain ⟨hs₀_lt, hs₀_ne⟩ := Nat.find_spec hpre
      have hs₀_pre : ∀ s < s₀, b s = x s := fun s hs ↦ by
        by_contra hne; exact Nat.find_min hpre hs ⟨hs.trans hs₀_lt, hne⟩
      have hs₀_lt_b : b s₀ < x s₀ := lt_of_le_of_ne (Pi.apply_le_of_toLex hb_le hs₀_pre) hs₀_ne
      exact (toLex_lt_of_prefix_eq (k := s₀) (fun s hs ↦ by
        rw [prependWord_apply_of_lt (by simp; omega), getElem_prefixList,
          ← hmatch s (hs.trans hs₀_lt)]
        exact hs₀_pre s hs) (by
        rw [prependWord_apply_of_lt (by simp; omega), getElem_prefixList, ← hmatch s₀ hs₀_lt]
        exact hs₀_lt_b)).le
  rintro _ ⟨c, rfl⟩
  rw [mem_holeShift_iff_le_or_le]
  intro r
  rcases hshift_decomp r c with ⟨i, hi_lt, c', hsh_eq⟩ | ⟨j, hj_lt, c', hsh_eq⟩
  · rw [hsh_eq]
    rcases fin2_eq_zero_or_one (a i) with hai0 | hai1
    · exact .inl (hbound_le_a (shift i a) (shift i a) (n - i) c'
        (((mem_holeShift_iff_of_zero_one ha0 hb0).mp ha_mem).1 i hai0)
        (fun _ _ ↦ rfl) (by rw [shift_apply, Nat.add_sub_of_le hi_lt.le]; exact han_one_and_b.2))
    · have hb_kvi1 : b (kv₀ + i) = 1 := by
        have h1 := (hdv kv₀ hkv₀).1 i hi_lt; rwa [shift_apply, hai1] at h1
      exact .inr (hbound_ge_b (shift (kv₀ + i) b) (shift i a) (n - i) c'
        (((mem_holeShift_iff_of_zero_one ha0 hb0).mp hb_mem).2 _ hb_kvi1)
        (fun s hs ↦ by simpa [shift_apply, Nat.add_assoc] using (hdv kv₀ hkv₀).1 (i + s) (by omega))
        (by simpa [shift_apply, show kv₀ + i + (n - i) = kv₀ + n by omega] using han_one_and_b.1))
  · rw [hsh_eq]
    rcases fin2_eq_zero_or_one (b j) with hbj0 | hbj1
    · have ha_kuj0 : a (ku₀ + j) = 0 := by
        have h1 := (hdu ku₀ hku₀).1 j hj_lt; rwa [shift_apply, hbj0] at h1
      exact .inl (hbound_le_a (shift (ku₀ + j) a) (shift j b) (m - j) c'
        (((mem_holeShift_iff_of_zero_one ha0 hb0).mp ha_mem).1 _ ha_kuj0)
        (fun s hs ↦ by simpa [shift_apply, Nat.add_assoc] using (hdu ku₀ hku₀).1 (j + s) (by omega))
        (by simpa [shift_apply, show ku₀ + j + (m - j) = ku₀ + m by omega] using hbm_zero_and_a.2))
    · exact .inr (hbound_ge_b (shift j b) (shift j b) (m - j) c'
        (((mem_holeShift_iff_of_zero_one ha0 hb0).mp hb_mem).2 j hbj1)
        (fun _ _ ↦ rfl) (by rw [shift_apply, Nat.add_sub_of_le hj_lt.le]; exact hbm_zero_and_a.1))

end Papers.arxiv_2509_04227
