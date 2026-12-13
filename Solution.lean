module

public import Defs

@[expose] public section

namespace Mathoverflow75792

private theorem Reachable.complexity_le {m n : ℕ} (h : Reachable m n) : complexity m ≤ n := by
  unfold Mathoverflow75792.complexity
  split_ifs with h'
  · subst h'; exact absurd h (not_reachable_zero_fst n)
  exact Nat.find_min' _ h

private theorem Reachable.complexity {n : ℕ} (hn : 0 < n) : Reachable n (complexity n) := by
  unfold Mathoverflow75792.complexity
  rw [dite_eq_right (ne_of_gt hn)]
  exact Nat.find_spec _

private theorem Reachable.pow (m n : ℕ) (hm : 0 < m) (hn : 0 < n) : Reachable (m ^ n) (m * n) := by
  induction hn with
  | refl => convert Reachable.self m hm <;> simp
  | step hn ih => exact .mul ih (.self m hm)

private theorem two_le_of_reachable_two {b : ℕ} (h : Reachable 2 b) : 2 ≤ b := by
  by_contra hlt
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl
  · exact not_reachable_zero_snd 2 h
  · rw [reachable_iff_of_two_le 2 1 (by decide)] at h
    rcases h with ⟨_, _, _, _, n₁, hn₁, n₂, hn₂, hsum, _⟩
    omega

private theorem one_add_cube_le_three_pow {n a b : ℕ}
    (hn : Reachable n b) (ha : 1 ≤ a) (ih : n ^ 3 ≤ 3 ^ b) :
    (1 + n) ^ 3 ≤ 3 ^ (a + b) := by
  obtain ⟨n', b', rfl, rfl⟩ := hn.dec
  rcases lt_or_ge (n' + 1) 3 with hsmall | hge3
  · have hcases : n' = 0 ∨ n' = 1 := by omega
    rcases hcases with rfl | rfl
    · have hpow : 3 ^ 2 ≤ 3 ^ (a + (b' + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      exact le_trans (by decide : (1 + (0 + 1)) ^ 3 ≤ 3 ^ 2) hpow
    · have hb2 : 2 ≤ b' + 1 := two_le_of_reachable_two hn
      have hpow : 3 ^ 3 ≤ 3 ^ (a + (b' + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      exact le_trans (by decide : (1 + (1 + 1)) ^ 3 ≤ 3 ^ 3) hpow
  · have hcub : (1 + (n' + 1)) ^ 3 ≤ 3 * (n' + 1) ^ 3 := by
      have h2 : 2 ≤ n' := by omega
      have hsq : 4 ≤ n' * n' := Nat.mul_le_mul h2 h2
      have hcu : 2 * (n' * n') ≤ n' * (n' * n') := Nat.mul_le_mul_right _ h2
      nlinarith
    have ha1 : 3 ^ 1 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha
    calc (1 + (n' + 1)) ^ 3
        ≤ 3 * (n' + 1) ^ 3 := hcub
      _ = 3 ^ 1 * (n' + 1) ^ 3 := by simp
      _ ≤ 3 ^ a * 3 ^ (b' + 1) := Nat.mul_le_mul ha1 ih
      _ = 3 ^ (a + (b' + 1)) := (pow_add 3 a (b' + 1)).symm

/-- Selfridge's lower bound: every number `m` reachable in `k` steps satisfies `m ^ 3 ≤ 3 ^ k`. -/
private theorem reachable_cube_le_three_pow {m k : ℕ} (h : Reachable m k) : m ^ 3 ≤ 3 ^ k := by
  induction h with
  | one => decide
  | @mul m n a b _ _ ihm ihn =>
    rw [mul_pow, pow_add]
    exact Nat.mul_le_mul ihm ihn
  | @add m n a b hm hn ihm ihn =>
    obtain ⟨m', a', rfl, rfl⟩ := hm.dec
    obtain ⟨n', b', rfl, rfl⟩ := hn.dec
    rcases eq_or_ne m' 0 with rfl | hm0
    · exact one_add_cube_le_three_pow hn (by omega) ihn
    · rcases eq_or_ne n' 0 with rfl | hn0
      · rw [add_comm, add_comm (a' + 1) (b' + 1)]
        exact one_add_cube_le_three_pow hm (by omega) ihm
      · have hle : (m' + 1) + (n' + 1) ≤ (m' + 1) * (n' + 1) := by
          have hm1 : 1 ≤ m' := by omega
          have hn1 : 1 ≤ n' := by omega
          have hmn : 1 ≤ m' * n' := Nat.mul_le_mul hm1 hn1
          nlinarith
        calc ((m' + 1) + (n' + 1)) ^ 3
            ≤ ((m' + 1) * (n' + 1)) ^ 3 := Nat.pow_le_pow_left hle 3
          _ = (m' + 1) ^ 3 * (n' + 1) ^ 3 := mul_pow _ _ 3
          _ ≤ 3 ^ (a' + 1) * 3 ^ (b' + 1) := Nat.mul_le_mul ihm ihn
          _ = 3 ^ ((a' + 1) + (b' + 1)) := (pow_add 3 _ _).symm

/-- Is `3n` the complexity of `3^n` for `0 < n`? Answer: Yes, by John Selfridge.

Reference: https://arxiv.org/abs/1207.4841
-/
theorem complexity_three_pow : ∀ n : ℕ, 0 < n → complexity (3 ^ n) = 3 * n := by
  intro n hn
  apply le_antisymm
  · exact (Reachable.pow 3 n (by decide) hn).complexity_le
  · have hpos : 0 < 3 ^ n := Nat.pos_of_ne_zero (by positivity)
    have hcube : (3 ^ n) ^ 3 ≤ 3 ^ complexity (3 ^ n) :=
      reachable_cube_le_three_pow (Reachable.complexity hpos)
    rw [← pow_mul, mul_comm n 3] at hcube
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hcube

end Mathoverflow75792
