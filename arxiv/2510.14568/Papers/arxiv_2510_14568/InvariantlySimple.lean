module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niccolo' Castronuovo, Alberto Dennunzio,
   Luciano Margara, "Decidability and Characterization of Expansivity for Group Cellular
   Automata", arXiv:2510.14568, https://arxiv.org/abs/2510.14568. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Papers.arxiv_2510_14568.Defs

import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith

/-!
# Structure Theorem for Finite Invariantly Simple Groups

Formalizes the classical characterization of finite invariantly simple (characteristically simple)
groups (`main.tex:496`) from *Decidability and Characterization of Expansivity for Group Cellular
Automata* (`arXiv:2510.14568`).

## Main results

- `invariantlySimple_equiv_pi_simple`: every nontrivial finite invariantly simple group is
  isomorphic to `Fin m → S` for a finite simple group `S` and `m ≥ 1` (`main.tex:496`).
- `invariantlySimple_commGroup_equiv_zmod_pi`: every nontrivial finite abelian invariantly simple
  group is isomorphic to `Fin m → Multiplicative (ZMod p)` for a prime `p` and `m ≥ 1`.
-/

public section

namespace Papers.arxiv_2510_14568

/-- Every nontrivial finite invariantly simple group `G` is isomorphic to a finite direct power
`Fin m → S` of a finite simple group `S` with `0 < m` (`main.tex:496`). -/
theorem invariantlySimple_equiv_pi_simple.{u} {G : Type u} [Group G] [Finite G] [Nontrivial G]
    (hIS : IsInvariantlySimple G) :
    ∃ (S : Type u) (_ : Group S) (_ : Finite S) (_ : IsSimpleGroup S) (m : ℕ),
      0 < m ∧ Nonempty (G ≃* (Fin m → S)) := by
  classical
  -- Step 1: Pick a proper normal subgroup `N ◁ G` minimizing `Nat.card (G ⧸ N)`.
  have hex_k : ∃ k : ℕ, ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧ Nat.card (G ⧸ N) = k := by
    have hbot_norm : (⊥ : Subgroup G).Normal :=
      ⟨fun n hn g ↦ by rw [Subgroup.mem_bot.mp hn]; simp⟩
    refine ⟨Nat.card (G ⧸ (⊥ : Subgroup G)), ⊥, hbot_norm, ?_, rfl⟩
    intro hbt
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have hmem : g ∈ (⊥ : Subgroup G) := by rw [hbt]; trivial
    exact hg (Subgroup.mem_bot.mp hmem)
  let k₀ : ℕ := Nat.find hex_k
  obtain ⟨N, hN_norm, hN_ne, hN_card⟩ := Nat.find_spec hex_k
  have hN_card' : Nat.card (G ⧸ N) = k₀ := hN_card
  have hk₀_min : ∀ M : Subgroup G, M.Normal → M ≠ ⊤ → k₀ ≤ Nat.card (G ⧸ M) := by
    intro M hM_norm hM_ne
    by_contra hlt
    exact Nat.find_min hex_k (not_le.mp hlt) ⟨M, hM_norm, hM_ne, rfl⟩
  let S : Type u := G ⧸ N
  have hS_fin : Finite S := Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective
  have hS_nt : Nontrivial S := by
    have hex_g : ∃ g : G, g ∉ N := by
      by_contra hall; push Not at hall
      exact hN_ne (eq_top_iff.mpr fun g _ ↦ hall g)
    obtain ⟨g, hg⟩ := hex_g
    refine ⟨⟨QuotientGroup.mk g, 1, fun h ↦ hg ?_⟩⟩
    have := QuotientGroup.eq.mp h
    simpa using this
  -- Step 2: `S = G ⧸ N` is a finite simple group.
  have hS_simple : IsSimpleGroup S := by
    refine ⟨fun K hK_norm ↦ ?_⟩
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨hK_bot, hK_top⟩
    let M : Subgroup G := K.comap (QuotientGroup.mk' N)
    have hM_norm : M.Normal := hK_norm.comap (QuotientGroup.mk' N)
    have hM_ne_top : M ≠ ⊤ := by
      intro hMtop
      apply hK_top
      rw [eq_top_iff]
      intro q _
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
      have hg : g ∈ M := by rw [hMtop]; trivial
      exact hg
    have hN_le_M : N ≤ M := fun g hg ↦ by
      change QuotientGroup.mk' N g ∈ K
      have h1 : QuotientGroup.mk' N g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
      rw [h1]; exact K.one_mem
    have hN_lt_M : N < M := by
      rw [lt_iff_le_and_ne]
      refine ⟨hN_le_M, fun hNM ↦ hK_bot ?_⟩
      rw [eq_bot_iff]
      intro q hq
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
      have hgM : g ∈ M := hq
      rw [← hNM] at hgM
      exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr hgM)
    have hcard_lt : Nat.card N < Nat.card M := by
      have hsub : ∃ g ∈ M, g ∉ N := by
        by_contra hall; push Not at hall
        exact hN_lt_M.ne (le_antisymm hN_le_M hall)
      obtain ⟨g₀, hg₀M, hg₀N⟩ := hsub
      let incl : N → M := fun x ↦ ⟨x.1, hN_le_M x.2⟩
      have hinj : Function.Injective incl := fun a b h ↦
        Subtype.ext (congrArg (Subtype.val : M → G) h)
      have hnsurj : ¬ Function.Surjective incl := fun hsurj ↦ by
        obtain ⟨a, ha⟩ := hsurj ⟨g₀, hg₀M⟩
        have hval : a.1 = g₀ := congrArg Subtype.val ha
        exact hg₀N (hval ▸ a.2)
      have : Fintype N := Fintype.ofFinite N
      have : Fintype M := Fintype.ofFinite M
      have hle : Nat.card N ≤ Nat.card M := by
        simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective incl hinj
      by_contra hge
      have heq : Nat.card N = Nat.card M := le_antisymm hle (not_lt.mp hge)
      have hfeq : Fintype.card N = Fintype.card M := by simpa [Nat.card_eq_fintype_card] using heq
      exact hnsurj ((Fintype.bijective_iff_injective_and_card incl).mpr ⟨hinj, hfeq⟩).2
    have hL1 := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    have hL2 := Subgroup.card_eq_card_quotient_mul_card_subgroup M
    have hQ_lt : Nat.card (G ⧸ M) < Nat.card (G ⧸ N) := by
      have : Finite (G ⧸ M) := Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective
      have hQM_pos : 0 < Nat.card (G ⧸ M) := Nat.card_pos
      have hN_pos : 0 < Nat.card N := Nat.card_pos
      nlinarith
    have hk_le := hk₀_min M hM_norm hM_ne_top
    omega
  -- Step 3: Every nontrivial homomorphism `ψ : G →* S` is surjective.
  have hsurj_of_ne : ∀ ψ : G →* S, ψ.ker ≠ ⊤ → Function.Surjective ψ := by
    intro ψ hker
    have hk_le : k₀ ≤ Nat.card (G ⧸ ψ.ker) := hk₀_min ψ.ker ψ.normal_ker hker
    have hcard_eq : Nat.card (G ⧸ ψ.ker) = Nat.card ψ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
    have : Fintype ψ.range := Fintype.ofFinite ψ.range
    have : Fintype S := Fintype.ofFinite S
    have hle_S : Nat.card ψ.range ≤ Nat.card S := by
      simpa [Nat.card_eq_fintype_card] using
        Fintype.card_le_of_injective (Subtype.val : ψ.range → S) Subtype.val_injective
    have hS_card : Nat.card S = k₀ := hN_card'
    have heq : Nat.card ψ.range = Nat.card S := by omega
    have hbij : Function.Bijective (Subtype.val : ψ.range → S) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨Subtype.val_injective, by simpa [Nat.card_eq_fintype_card] using heq⟩
    intro s
    obtain ⟨⟨_, ⟨g, rfl⟩⟩, hEq⟩ := hbij.2 s
    exact ⟨g, hEq⟩
  -- Step 4: `K = ⨅ (ψ : G →* S), ψ.ker` is fully invariant and `≤ N < ⊤`, hence `K = ⊥`.
  let K : Subgroup G := ⨅ ψ : G →* S, ψ.ker
  have hK_fi : IsFullyInvariant K := isFullyInvariant_iff.mpr fun φ g hg ↦ by
    rw [Subgroup.mem_iInf] at hg ⊢
    intro ψ
    exact hg (ψ.comp φ)
  have hK_le_N : K ≤ N := by
    intro g hg
    have h1 := Subgroup.mem_iInf.mp hg (QuotientGroup.mk' N)
    exact (QuotientGroup.eq_one_iff g).mp h1
  have hK_bot : K = ⊥ := by
    rcases (isInvariantlySimple_iff.mp hIS) K hK_fi with hbot | htop
    · exact hbot
    · exfalso
      apply hN_ne
      rw [eq_top_iff]
      exact fun g _ ↦ hK_le_N (by rw [htop]; trivial)
  -- Step 5: Pick a minimal finite family of surjective homs `ψ : Fin m → G →* S` with `⨅ ker = ⊥`.
  have hex_fam : ∃ m : ℕ, ∃ ψ : Fin m → (G →* S),
      (∀ i, Function.Surjective (ψ i)) ∧ (⨅ i, (ψ i).ker) = ⊥ := by
    have : Finite (G →* S) :=
      Finite.of_injective (fun f : G →* S ↦ (f : G → S)) DFunLike.coe_injective
    let SurjHoms := { ψ : G →* S // Function.Surjective ψ }
    have : Fintype SurjHoms := Fintype.ofFinite SurjHoms
    let e : Fin (Fintype.card SurjHoms) ≃ SurjHoms := (Fintype.equivFin SurjHoms).symm
    refine ⟨Fintype.card SurjHoms, fun i ↦ (e i).1, fun i ↦ (e i).2, ?_⟩
    rw [eq_bot_iff, ← hK_bot]
    intro g hg
    rw [Subgroup.mem_iInf] at hg ⊢
    intro ψ
    by_cases hker : ψ.ker = ⊤
    · rw [hker]; trivial
    · have hsurj := hsurj_of_ne ψ hker
      have := hg (e.symm ⟨ψ, hsurj⟩)
      simpa using this
  let m : ℕ := Nat.find hex_fam
  obtain ⟨ψ, hψ_surj, hψ_inf⟩ := Nat.find_spec hex_fam
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have hmem : g ∈ (⨅ i : Fin m, (ψ i).ker) := by
      rw [Subgroup.mem_iInf]
      intro i; exact absurd i.isLt (by omega)
    rw [hψ_inf] at hmem
    exact hg (Subgroup.mem_bot.mp hmem)
  -- Step 6: Build `Φ : G →* (Fin m → S)` and prove bijectivity via CRT + minimality of `m`.
  let Φ : G →* (Fin m → S) :=
    { toFun := fun g i ↦ ψ i g
      map_one' := by ext i; exact map_one (ψ i)
      map_mul' := fun a b ↦ by ext i; exact map_mul (ψ i) a b }
  have hΦ_inj : Function.Injective Φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro g hg
    rw [← hψ_inf, Subgroup.mem_iInf]
    intro i
    exact congrFun hg i
  have hΦ_surj : Function.Surjective Φ := by
    have hex_coord :
        ∀ (i : Fin m) (s : S), ∃ g : G, ψ i g = s ∧ ∀ j : Fin m, j ≠ i → ψ j g = 1 := by
      intro i s
      let I : Subgroup G := ⨅ (j : Fin m) (_ : j ≠ i), (ψ j).ker
      have hI_norm : I.Normal := by
        refine ⟨fun n hn g ↦ ?_⟩
        rw [Subgroup.mem_iInf] at hn ⊢
        intro j
        rw [Subgroup.mem_iInf]
        intro hji
        have hnj := Subgroup.mem_iInf.mp (hn j) hji
        exact (ψ j).normal_ker.conj_mem n hnj g
      have hI_ne_bot : I ≠ ⊥ := by
        intro hIbot
        let f : Fin (m - 1) → Fin m := fun k ↦
          if h : k.1 < i.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩
        have hf_surj_compl : ∀ j : Fin m, j ≠ i → ∃ k : Fin (m - 1), f k = j := by
          intro j hji
          by_cases hlt : j.1 < i.1
          · refine ⟨⟨j.1, by omega⟩, ?_⟩
            dsimp only [f]; simp only [hlt, ↓reduceDIte]
          · have hgt : i.1 < j.1 := by
              have hne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
              omega
            refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
            dsimp only [f]
            have hnot : ¬ (j.1 - 1 < i.1) := by omega
            simp only [hnot, ↓reduceDIte]
            ext; dsimp only; omega
        have hinf' : (⨅ k : Fin (m - 1), (ψ (f k)).ker) = ⊥ := by
          rw [eq_bot_iff, ← hIbot]
          intro g hg
          rw [Subgroup.mem_iInf] at hg ⊢
          intro j
          rw [Subgroup.mem_iInf]
          intro hji
          obtain ⟨k, rfl⟩ := hf_surj_compl j hji
          exact hg k
        exact Nat.find_min hex_fam (show m - 1 < m by omega)
          ⟨fun k ↦ ψ (f k), fun k ↦ hψ_surj (f k), hinf'⟩
      have hI_not_le : ¬ I ≤ (ψ i).ker := by
        intro hle
        apply hI_ne_bot
        rw [eq_bot_iff, ← hψ_inf]
        intro g hg
        rw [Subgroup.mem_iInf]
        intro j
        by_cases hji : j = i
        · subst hji; exact hle hg
        · exact Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hg j) hji
      have hmap_norm : (I.map (ψ i)).Normal := hI_norm.map (ψ i) (hψ_surj i)
      have hmap_ne_bot : I.map (ψ i) ≠ ⊥ := by
        intro hbot
        apply hI_not_le
        intro g hg
        have hmem : ψ i g ∈ I.map (ψ i) := Subgroup.mem_map_of_mem (ψ i) hg
        rw [hbot] at hmem
        exact Subgroup.mem_bot.mp hmem
      have hmap_top : I.map (ψ i) = ⊤ :=
        (hmap_norm.eq_bot_or_eq_top).resolve_left hmap_ne_bot
      have hs_mem : s ∈ I.map (ψ i) := by rw [hmap_top]; trivial
      rcases Subgroup.mem_map.mp hs_mem with ⟨g, hgI, hgs⟩
      refine ⟨g, hgs, fun j hji ↦ Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hgI j) hji⟩
    intro v
    choose gv hgv_eq hgv_zero using fun i ↦ hex_coord i (v i)
    refine ⟨((List.finRange m).map gv).prod, ?_⟩
    ext i
    change ψ i (((List.finRange m).map gv).prod) = v i
    rw [map_list_prod, List.map_map]
    have hprod_eq : ∀ (l : List (Fin m)), l.Nodup →
        (l.map (fun j ↦ ψ i (gv j))).prod = if i ∈ l then v i else 1 := by
      intro l hnd
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.prod_cons, ih hnd.2]
        by_cases hai : a = i
        · subst hai
          have hnot : a ∉ l := hnd.1
          simp [hnot, hgv_eq a]
        · rw [hgv_zero a i (Ne.symm hai), one_mul]
          simp [Ne.symm hai]
    exact (hprod_eq (List.finRange m) (List.nodup_finRange m)).trans (by simp [List.mem_finRange])
  exact ⟨S, inferInstance, hS_fin, hS_simple, m, hm_pos,
    ⟨MulEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩⟩⟩

/-- Every nontrivial finite abelian invariantly simple group `G` is isomorphic to
`Fin m → Multiplicative (ZMod p)` for a prime `p` and `m ≥ 1`. -/
theorem invariantlySimple_commGroup_equiv_zmod_pi {G : Type*} [CommGroup G] [Finite G]
    [Nontrivial G] (hIS : IsInvariantlySimple G) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (m : ℕ),
      0 < m ∧ Nonempty (G ≃* (Fin m → Multiplicative (ZMod p))) := by
  classical
  obtain ⟨S, _, hS_fin, hS_simple, m, hm_pos, ⟨e⟩⟩ := invariantlySimple_equiv_pi_simple hIS
  let i0 : Fin m := ⟨0, hm_pos⟩
  have hS_comm : ∀ a b : S, a * b = b * a := fun a b ↦ by
    let xa : G := e.symm (fun _ ↦ a)
    let xb : G := e.symm (fun _ ↦ b)
    have hcomm := congrFun (congrArg e (mul_comm xa xb)) i0
    simpa [xa, xb] using hcomm
  obtain ⟨g₀, hg₀_ne⟩ := exists_ne (1 : S)
  have hord_gt1 : 1 < orderOf g₀ := by
    have hpos : 0 < orderOf g₀ := orderOf_pos g₀
    have hne1 : orderOf g₀ ≠ 1 := fun h1 ↦ hg₀_ne (orderOf_eq_one_iff.mp h1)
    omega
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : orderOf g₀ ≠ 1)
  have hpFact : Fact p.Prime := ⟨hp⟩
  let x : S := g₀ ^ (orderOf g₀ / p)
  have hx_ord : orderOf x = p := by
    dsimp only [x]
    rw [orderOf_pow]
    have hdiv_dvd : orderOf g₀ / p ∣ orderOf g₀ := Nat.div_dvd_of_dvd hdvd
    rw [Nat.gcd_eq_right hdiv_dvd, Nat.div_div_self hdvd (Nat.pos_iff_ne_zero.mp (orderOf_pos g₀))]
  have hx_ne : x ≠ 1 := fun h1 ↦ hp.ne_one (by rw [← hx_ord, h1, orderOf_one])
  have hzpow_top : Subgroup.zpowers x = ⊤ := by
    have hnorm : (Subgroup.zpowers x).Normal :=
      ⟨fun n hn g ↦ by rw [hS_comm g n, mul_inv_cancel_right]; exact hn⟩
    rcases hnorm.eq_bot_or_eq_top with hbot | htop
    · exfalso
      have hmem : x ∈ (⊥ : Subgroup S) := hbot ▸ Subgroup.mem_zpowers x
      exact hx_ne (Subgroup.mem_bot.mp hmem)
    · exact htop
  -- Build isomorphism `Multiplicative (ZMod p) ≃* S` sending `ofAdd a ↦ x ^ a.val`.
  have hpow_mod : ∀ k : ℕ, x ^ (k % p) = x ^ k := fun k ↦ by
    have hdiv : p * (k / p) + k % p = k := Nat.div_add_mod k p
    symm
    calc
      x ^ k = x ^ (p * (k / p) + k % p) := by rw [hdiv]
      _ = (x ^ p) ^ (k / p) * x ^ (k % p) := by rw [pow_add, pow_mul]
      _ = x ^ (k % p) := by rw [← hx_ord, pow_orderOf_eq_one, one_pow, one_mul]
  let φ : Multiplicative (ZMod p) →* S :=
    { toFun := fun a ↦ x ^ (a.toAdd.val)
      map_one' := by
        change x ^ (0 : ZMod p).val = 1
        simp
      map_mul' := fun a b ↦ by
        change x ^ ((a.toAdd + b.toAdd).val) = x ^ a.toAdd.val * x ^ b.toAdd.val
        rw [ZMod.val_add, hpow_mod, pow_add] }
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro a ha
    change x ^ a.toAdd.val = 1 at ha
    have hdvd_a : orderOf x ∣ a.toAdd.val := orderOf_dvd_of_pow_eq_one ha
    rw [hx_ord] at hdvd_a
    have hlt : a.toAdd.val < p := ZMod.val_lt a.toAdd
    have hv0 : a.toAdd.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_a hlt
    have ha0 : a.toAdd = 0 := by
      rw [← ZMod.natCast_zmod_val a.toAdd, hv0, Nat.cast_zero]
    exact Subgroup.mem_bot.mpr (Multiplicative.toAdd.injective ha0)
  have hφ_surj : Function.Surjective φ := by
    intro s
    have hs : s ∈ Subgroup.zpowers x := by rw [hzpow_top]; trivial
    rcases Subgroup.mem_zpowers_iff.mp hs with ⟨k, rfl⟩
    let r : ℕ := (k % (p : ℤ)).toNat
    have hp_ne_z : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hr_lt : r < p := by
      have h1 := Int.emod_lt_of_pos k (show (0 : ℤ) < p by exact_mod_cast hp.pos)
      have h2 := Int.emod_nonneg k hp_ne_z
      omega
    refine ⟨Multiplicative.ofAdd (r : ZMod p), ?_⟩
    change x ^ ((r : ZMod p).val) = x ^ k
    rw [ZMod.val_natCast_of_lt hr_lt]
    have hdiv : (p : ℤ) * (k / (p : ℤ)) + k % (p : ℤ) = k := Int.mul_ediv_add_emod k (p : ℤ)
    have hmod_nn : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k hp_ne_z
    have hr_eq : (r : ℤ) = k % (p : ℤ) := by dsimp only [r]; omega
    symm
    calc
      x ^ k = x ^ ((p : ℤ) * (k / (p : ℤ)) + k % (p : ℤ)) := by rw [hdiv]
      _ = (x ^ (p : ℤ)) ^ (k / (p : ℤ)) * x ^ (k % (p : ℤ)) := by rw [zpow_add, zpow_mul]
      _ = (x ^ p) ^ (k / (p : ℤ)) * x ^ (r : ℤ) := by rw [zpow_natCast, hr_eq]
      _ = x ^ (r : ℤ) := by rw [← hx_ord, pow_orderOf_eq_one, one_zpow, one_mul]
      _ = x ^ r := zpow_natCast x r
  let eS : S ≃* Multiplicative (ZMod p) := (MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm
  let ePi : (Fin m → S) ≃* (Fin m → Multiplicative (ZMod p)) :=
    MulEquiv.piCongrRight fun _ ↦ eS
  exact ⟨p, hpFact, m, hm_pos, ⟨e.trans ePi⟩⟩

end Papers.arxiv_2510_14568
