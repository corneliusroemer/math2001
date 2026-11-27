.. _contradiction:

Proof by contradiction
----------------------

.. _contradiction_ex1:

Example
~~~~~~~

.. admonition:: Problem

   Show that it is not true that for all real numbers :math:`x`, we have :math:`x^2\geq x`.

.. admonition:: Solution

   Suppose that for all real numbers :math:`x`, we have :math:`x^2\geq x`.  Then in particular
   :math:`0.5^2\geq 0.5`, but this is false, contradiction.

.. code-block:: lean

   example : ¬ (∀ x : ℝ, x ^ 2 ≥ x) := by
     intro h
     have : 0.5 ^ 2 ≥ 0.5 := h 0.5
     numbers at this

Example
~~~~~~~

.. admonition:: Problem

   Show that 13 is not a multiple of 3.

In the past we have established non-divisibility facts using the theorem
``Nat.not_dvd_of_exists_lt_and_lt``.  But now we finally have the tools to do this from first
principles.

.. admonition:: Solution

   Suppose that 13 were a multiple of 3.  Then there would exist a natural number :math:`k` such that
   :math:`13=3k`.

   Case 1, :math:`k \le 4`: Then

   .. math::

      13 &= 3k \\
      &\le 3\cdot 4,

   contradiction.

   Case 2, :math:`k \ge 5`: Then

   .. math::

      13 &= 3k \\
      &\ge 3\cdot 5,

   contradiction.

.. code-block:: lean

   example : ¬ 3 ∣ 13 := by
     intro H
     obtain ⟨k, hk⟩ := H
     obtain h4 | h5 := le_or_succ_le k 4
     · have h :=
       calc 13 = 3 * k := hk
         _ ≤ 3 * 4 := by rel [h4]
       numbers at h
     · sorry

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`x` and :math:`y` be real numbers and suppose that :math:`x+y=0`.  Show that it is not
   possible for both :math:`x` and :math:`y` to be positive.

.. admonition:: Solution

   Suppose that :math:`x` and :math:`y` were both positive.  Then

   .. math::

      0 &= x+y \\
      &> 0,

   contradiction.

.. code-block:: lean

   example {x y : ℝ} (h : x + y = 0) : ¬(x > 0 ∧ y > 0) := by
     intro h
     obtain ⟨hx, hy⟩ := h
     have H :=
     calc 0 = x + y := by rw [h]
       _ > 0 := by extra
     numbers at H

.. _sq_ne_two':

Example
~~~~~~~

.. admonition:: Problem

   Show that there does not exist a natural number :math:`n`, such that :math:`n^2=2`.

(Compare this with :numref:`Example %s <sq_ne_two>`.)

.. admonition:: Solution

   Suppose that some integer :math:`n` satisfied :math:`n^2=2`.

   Case 1, :math:`n \le 1`: Then

   .. math::

      2 &= n^2 \\
      &\le 1^2,

   contradiction.

   Case 2, :math:`n \ge 2`: Then

   .. math::

      2 &= n^2 \\
      &\ge 2^2,

   contradiction.

.. code-block:: lean

   example : ¬ (∃ n : ℕ, n ^ 2 = 2) := by
     sorry

.. _even_iff_not_odd:

Example
~~~~~~~

.. admonition:: Lemma

   Show that an integer :math:`n` is even if and only if it is not odd.

.. admonition:: Proof

   First, let :math:`n` be even, and suppose that it were also odd.  Then :math:`n\equiv 0\mod 2`
   but also :math:`n\equiv 1\mod 2`.  So

   .. math::

      0 &\equiv n \mod 2 \\
      &\equiv 1\mod 2,

   contradiction.

   Now, suppose that :math:`n` is not odd.  Since :math:`n` has to be either even or odd, it is even.

We record this for future use in Lean problems under the name ``Int.even_iff_not_odd``.

.. code-block:: lean

   example (n : ℤ) : Int.Even n ↔ ¬ Int.Odd n := by
     constructor
     · intro h1 h2
       rw [Int.even_iff_modEq] at h1
       rw [Int.odd_iff_modEq] at h2
       have h :=
       calc 0 ≡ n [ZMOD 2] := by rel [h1]
         _ ≡ 1 [ZMOD 2] := by rel [h2]
       numbers at h -- contradiction!
     · intro h
       obtain h1 | h2 := Int.even_or_odd n
       · apply h1
       · contradiction

Now repeat the process to characterise "not-even."

.. admonition:: Lemma

   Show that an integer :math:`n` is odd if and only if it is not even.

.. code-block:: lean

   example (n : ℤ) : Int.Odd n ↔ ¬ Int.Even n := by
     sorry

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`n` be an integer.  Show that :math:`n^2\not\equiv 2 \mod 3`.

.. admonition:: Solution

   Suppose that  :math:`n^2\equiv 2 \mod 3`.
   We consider cases according to the residue of :math:`n` modulo 3.

   If :math:`n\equiv 0 \mod 3`, then

   .. math::

      0 &= 0^2 \\
      &\equiv n^2 \mod 3 \\
      &\equiv 2 \mod 3,

   contradiction.

   If :math:`n\equiv 1 \mod 3`, then

   .. math::

      1 &= 1^2 \\
      &\equiv n^2 \mod 3 \\
      &\equiv 2 \mod 3,

   contradiction.

   Finally, if :math:`n\equiv 2 \mod 3`, then

   .. math::

      1 &\equiv 1 + 3 \cdot 1\mod 3\\
      &=2^2 \\
      &\equiv n^2 \mod 3 \\
      &\equiv 2 \mod 3,

   contradiction.

.. code-block:: lean

   example (n : ℤ) : ¬(n ^ 2 ≡ 2 [ZMOD 3]) := by
     intro h
     mod_cases hn : n % 3
     · have h :=
       calc (0:ℤ) = 0 ^ 2 := by numbers
         _ ≡ n ^ 2 [ZMOD 3] := by rel [hn]
         _ ≡ 2 [ZMOD 3] := by rel [h]
       numbers at h -- contradiction!
     · sorry
     · sorry

.. _not_prime_proof:

Example
~~~~~~~

We can now pay a couple of debts.  First, there is this theorem, first mentioned in
:numref:`Example %s <not_prime>`:

.. admonition:: Theorem

   Let :math:`p`, :math:`k` and :math:`l` be natural numbers, with :math:`k\ne 1`, :math:`k\ne p`, and
   :math:`p=kl`.  Then :math:`p` is not prime.

.. admonition:: Proof

   :math:`k` is a factor of :math:`p`.  If :math:`p` were prime, then by definition for any factor
   :math:`x` of :math:`p` either
   :math:`x=1` or :math:`x=p`, so in particular :math:`k=1` or :math:`k=p`. But either of these
   contradicts a hypothesis.

.. code-block:: lean

   example {p : ℕ} (k l : ℕ) (hk1 : k ≠ 1) (hkp : k ≠ p) (hkl : p = k * l) :
       ¬(Prime p) := by
     have hk : k ∣ p
     · use l
       apply hkl
     intro h
     obtain ⟨h2, hfact⟩ := h
     have : k = 1 ∨ k = p := hfact k hk
     obtain hk1' | hkp' := this
     · contradiction
     · contradiction

.. _not_divisible_proof:

Example
~~~~~~~

Secondly, there is this theorem, first mentioned in :numref:`Example %s <not_divisible>`:

.. admonition:: Theorem

   Let :math:`a` and :math:`b` be integers.  If there exists an
   integer :math:`q` such that :math:`bq<a<b(q + 1)`, then :math:`a` is not a multiple
   of :math:`b`.

This is the lemma we have invoked in Lean as ``Int.not_dvd_of_exists_lt_and_lt``.

.. admonition:: Proof

   Suppose for the sake of contradiction that :math:`a` is a multiple of :math:`b`. Then there exists
   an integer :math:`k` such that :math:`a=bk`.  Also, let :math:`q` be an integer such that
   :math:`b q<a<b(q + 1)`.

   We first note that

   .. math::

      0 &= a - a\\
      &< b(q+1)-bq\\
      &=b.

   Now let us reason from the two known inequalities separately. We first observe that

   .. math::

      bk &=a \\
        & < b(q+1),

   and so (since :math:`b>0`) we have :math:`k < q+1`.

   We next observe that

   .. math::

      bq &< a \\
        & =bk,

   and so  (since :math:`b>0`) we have :math:`q < k`, thus :math:`q+1 \le k`.

   These two facts contradict each other, so :math:`a` must not be a multiple of :math:`b` after all.

.. code-block:: lean

   example (a b : ℤ) (h : ∃ q, b * q < a ∧ a < b * (q + 1)) : ¬b ∣ a := by
     intro H
     obtain ⟨k, hk⟩ := H
     obtain ⟨q, hq₁, hq₂⟩ := h
     have hb :=
     calc 0 = a - a := by ring
       _ < b * (q + 1) - b * q := by rel [hq₁, hq₂]
       _ = b := by ring
     have h1 :=
     calc b * k = a := by rw [hk]
       _ < b * (q + 1) := hq₂
     cancel b at h1
     sorry

.. _better_prime_test:

Example
~~~~~~~

We also establish a test for primality which will be more efficient than the test from
:numref:`Example %s <prime_test>`.

.. admonition:: Theorem

   Let :math:`p` be a natural number which is at least 2. Let :math:`T` be another natural number,
   whose square is greater than :math:`p`, and suppose that every natural number :math:`m`
   for which :math:`1<m<T` is not a factor of :math:`p`.  Then :math:`p` is prime.

(Notice that in the :numref:`Example %s <prime_test>` test we had to check that every number up to
:math:`p` was not a factor of :math:`p`; with this test we only need to check the numbers up to
approximately the square root of :math:`p`.)

.. admonition:: Proof

   By the prime test from :numref:`Example %s <prime_test>`, it suffices to show that every natural
   number :math:`m` with :math:`1<m<p` is not a factor of :math:`p`.  Let :math:`m` be such a natural
   number.  If :math:`m < T` then by hypothesis :math:`m` is not a factor of :math:`p`.

   So suppose that :math:`T \le  m`, and that :math:`m` is a factor of :math:`p`.  Then there exists a
   natural number :math:`l` such that :math:`p= ml`.  The natural number :math:`l` is a factor of
   :math:`p`, too.

   We claim that :math:`1<l`.  It will suffice to show that :math:`m \cdot 1 < ml`, and indeed,

   .. math::

      m\cdot 1 &=m \\
        & < p\\
        &=ml.

   We also claim that :math:`l<T`.  It will suffice to show that :math:`Tl < T \cdot T`, and indeed,

   .. math::

      Tl & \le ml \\
        & =p\\
        &< T^2\\
        &=T\cdot T.

   Since we have established that :math:`1<l<T`, by hypothesis :math:`l` is not a factor of
   :math:`p`, contradiction.  So :math:`m` must not be a factor of :math:`p` after all.

.. code-block:: lean

   example {p : ℕ} (hp : 2 ≤ p)  (T : ℕ) (hTp : p < T ^ 2)
       (H : ∀ (m : ℕ), 1 < m → m < T → ¬ (m ∣ p)) :
       Prime p := by
     apply prime_test hp
     intro m hm1 hmp
     obtain hmT | hmT := lt_or_le m T
     · apply H m hm1 hmT
     intro h_div
     obtain ⟨l, hl⟩ := h_div
     have : l ∣ p
     · sorry
     have hl1 :=
       calc m * 1 = m := by ring
         _ < p := hmp
         _ = m * l := hl
     cancel m at hl1
     have hl2 : l < T
     · sorry
     have : ¬ l ∣ p := H l hl1 hl2
     contradiction

We record this for future use under the Lean name ``better_prime_test``.

Here's an example of how this prime-testing lemma is used.  I have left some of the later cases
for you to check.

.. admonition:: Problem

   Show that 79 is prime.

.. admonition:: Solution

   Clearly :math:`2 \le 79`.  Also notice that :math:`79<9^2`. Let :math:`m` be a natural number with
   :math:`1<m<9`.  We will show that 79 is not a multiple of :math:`m`. There are seven cases to
   check:

   **Case 1** (:math:`m=2`):  Since 79 lies between the consecutive multiples
   :math:`2\cdot 39` and :math:`2 \cdot 40` of 2, it is not a multiple of 2.

   **Case 2** (:math:`m=3`):  Since 79 lies between the consecutive multiples
   :math:`3\cdot 26` and :math:`3 \cdot 27` of 3, it is not a multiple of 3.

   **Case 3** (:math:`m=4`):  Since 79 lies between the consecutive multiples
   :math:`4\cdot 19` and :math:`4 \cdot 20` of 4, it is not a multiple of 4.

   (etc. for 5, 6, 7 and 8)

.. code-block:: lean

   example : Prime 79 := by
     apply better_prime_test (T := 9)
     · numbers
     · numbers
     intro m hm1 hm2
     apply Nat.not_dvd_of_exists_lt_and_lt
     interval_cases m
     · use 39
       constructor <;> numbers
     · use 26
       constructor <;> numbers
     · use 19
       constructor <;> numbers
     · sorry
     · sorry
     · sorry
     · sorry

Exercises
~~~~~~~~~

1. Show that there does not exist a real number :math:`t`, such that :math:`t \le 4` and
   :math:`t\geq 5`.

   .. code-block:: lean

      example : ¬ (∃ t : ℝ, t ≤ 4 ∧ t ≥ 5) := by
        sorry

2. Show that there does not exist a real number :math:`a`, such that :math:`a^2 \le 8` and
   :math:`a^3\geq 30`.

   .. code-block:: lean

      example : ¬ (∃ a : ℝ, a ^ 2 ≤ 8 ∧ a ^ 3 ≥ 30) := by
        sorry

3. Show that 7 is not even.

   .. code-block:: lean

      example : ¬ Int.Even 7 := by
        sorry

4. Let :math:`n` be an integer satisfying :math:`n+3=7`.  Show that :math:`n` cannot be both
   even and a solution to :math:`n^2=10`.

   .. code-block:: lean

      example {n : ℤ} (hn : n + 3 = 7) : ¬ (Int.Even n ∧ n ^ 2 = 10) := by
        sorry

5. Let :math:`x` be a real number satisfying :math:`x^2<9`.  Show that :math:`x` cannot be either
   less than or equal to -3, or greater than or equal to 3.

   .. code-block:: lean

      example {x : ℝ} (hx : x ^ 2 < 9) : ¬ (x ≤ -3 ∨ x ≥ 3) := by
        sorry

6. Show that there does not exist a natural number :math:`N`, such that every natural number
   greater than :math:`N` is even.

   .. code-block:: lean

      example : ¬ (∃ N : ℕ, ∀ k > N, Nat.Even k) := by
        sorry

7. Let :math:`n` be an integer.  Show that :math:`n^2\not\equiv 2 \mod 4`.

   .. code-block:: lean

      example (n : ℤ) : ¬(n ^ 2 ≡ 2 [ZMOD 4]) := by
        sorry

8. Show that 1 is not prime.

   We record this lemma for future use under the name ``not_prime_one``.

   .. code-block:: lean

      example : ¬ Prime 1 := by
        sorry

9. Show that 97 is prime.

   .. code-block:: lean

      example : Prime 97 := by
        sorry
