.. _iff:

"If and only if"
----------------

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`a` be a rational number.  Show that :math:`3a+1\le 7` if and only if :math:`a\le 2`.

The phrase "if and only if" means exactly what it sounds like.  In this problem we have to show
(1) if :math:`3a+1\le 7` then :math:`a\le 2` and (2) if :math:`a\le 2` then :math:`3a+1\le 7`.

.. admonition:: Solution

   First, suppose that :math:`3a+1\le 7`. Then

   .. math::

      a&=\frac{(3a+1)-1}{3}\\
      &\le \frac{7-1}{3}\\
      &=2.

   Conversely, suppose that :math:`a\le 2`.  Then

   .. math::

      3a+1&\le 3\cdot 2+1\\
      &=7.

In handwritten work, it is quite common to annotate the two directions with the symbols
:math:`\Rightarrow` and :math:`\Leftarrow` respectively:

.. admonition:: Solution

   :math:`\Rightarrow` Suppose that :math:`3a+1\le 7`. Then ...

   :math:`\Leftarrow` Suppose that :math:`a\le 2`.  Then ...

This is recommended for homework, tests, writing on the blackboard, etc.  In more formal writing
(such as this book) we omit such symbols and instead use words like "First" and
"Conversely" to signal the different parts of the proof.

In Lean, an "if and only if" is stated with the bi-implication symbol ``↔``.  Since, under the hood,
an "if and only if" is an "and" statement, we use the same tactic as for "and" goals:
``constructor``.

.. code-block:: lean

   example {a : ℚ} : 3 * a + 1 ≤ 7 ↔ a ≤ 2 := by
     constructor
     · intro h
       calc a = ((3 * a + 1) - 1) / 3 := by ring
         _ ≤ (7 - 1) / 3 := by rel [h]
         _ = 2 := by numbers
     · intro h
       calc 3 * a + 1 ≤ 3 * 2 + 1 := by rel [h]
         _ = 7 := by numbers

.. _bezout_iff:

Example
~~~~~~~

Let's modify :numref:`Example %s <bezout_prob1>` to be an if-and-only-if problem.  Now there are two
things to prove, one of which we did before.

.. admonition:: Problem

   Let :math:`n` be an integer. Show that :math:`5n` is a multiple of :math:`8` if and only if
   :math:`n` is.

.. admonition:: Solution

   Suppose that :math:`8\mid 5n`. Then there exists an integer :math:`a` such that :math:`5n=8a`.
   So

   .. math::

      n &= -3  (5  n) + 16 n \\
      &= -3  (8  a) + 16  n \\
      & = 8 (-3 a + 2  n),

   so :math:`8\mid n`.

   Conversely, suppose that :math:`8\mid n`. Then there exists an integer :math:`a` such that
   :math:`n=8a`. So

   .. math::

      5n &= 5(8a) \\
      &= 8(5a),

   so :math:`8\mid 5n`.

.. code-block:: lean

   example {n : ℤ} : 8 ∣ 5 * n ↔ 8 ∣ n := by
     constructor
     · intro hn
       obtain ⟨a, ha⟩ := hn
       use -3 * a + 2 * n
       calc
         n = -3 * (5 * n) + 16 * n := by ring
         _ = -3 * (8 * a) + 16 * n := by rw [ha]
         _ = 8 * (-3 * a + 2 * n) := by ring
     · intro hn
       obtain ⟨a, ha⟩ := hn
       use 5 * a
       calc 5 * n = 5 * (8 * a) := by rw [ha]
         _ = 8 * (5 * a) := by ring

.. _odd_iff_modeq:

Example
~~~~~~~

.. admonition:: Problem

   Show that an integer :math:`n` is odd, if and only if it is congruent to 1 modulo 2.

.. admonition:: Solution

   First, suppose that :math:`n` is odd.  Then there exists an integer :math:`k` such that
   :math:`n=2k+1`.  Therefore :math:`n-1=2k`, so :math:`n-1` is divisible by 2, so
   :math:`n\equiv 1\mod 2`.

   Conversely, suppose that :math:`n\equiv 1\mod 2`.  Then :math:`2\mid n -1`, so there exists an
   integer :math:`k` such :math:`n-1=2k`.  Thus :math:`n=2k+1` and so :math:`n` is odd.

We name this example ``Int.odd_iff_modEq`` for future use.

.. code-block:: lean

   theorem odd_iff_modEq (n : ℤ) : Odd n ↔ n ≡ 1 [ZMOD 2] := by
     constructor
     · intro h
       obtain ⟨k, hk⟩ := h
       dsimp [Int.ModEq]
       dsimp [(· ∣ ·)]
       use k
       addarith [hk]
     · sorry

.. _even_iff_modeq:

Example
~~~~~~~

Now do the same to characterise evenness.

.. admonition:: Problem

   Show that an integer :math:`n` is even, if and only if it is congruent to 0 modulo 2.

.. code-block:: lean

   theorem even_iff_modEq (n : ℤ) : Even n ↔ n ≡ 0 [ZMOD 2] := by
     constructor
     · intro h
       obtain ⟨k, hk⟩ := h
       dsimp [Int.ModEq]
       dsimp [(· ∣ ·)]
       use k
       addarith [hk]
     · sorry

Example
~~~~~~~

The high school concept of "solving" equations represents an "if and only if" problem: to solve an
equation, you state a list of numbers and prove that they satisfy the equation and no other numbers
do.

.. admonition:: Problem

   Let :math:`x` be a real number.  Show that :math:`x ^ 2 + x - 6 = 0`, if and only if :math:`x = -3`
   or :math:`x = 2`.

.. admonition:: Solution

   First, suppose that :math:`x ^ 2 + x - 6 = 0`.  Then

   .. math::

      (x+3)(x-2)&=x ^ 2 + x - 6\\
      &=0,

   so either :math:`x+3=0` or :math:`x-2=0`.  If the former, :math:`x=-3`; if the latter,
   :math:`x=2`.

   Conversely, if :math:`x=-3` then

   .. math::

      x ^ 2 + x - 6&=(-3)^2+(-3)-6\\
      &=0,

   and if :math:`x=2` then

   .. math::

      x ^ 2 + x - 6&=2^2+2-6\\
      &=0.

.. code-block:: lean

   example {x : ℝ} : x ^ 2 + x - 6 = 0 ↔ x = -3 ∨ x = 2 := by
     sorry

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`a` be an integer.  Show that :math:`a^2-5a+5 \le -1`, if and only if :math:`a` is 2
   or 3.

.. admonition:: Solution

   First, suppose that :math:`a^2-5a+5 \le -1`.  Then

   .. math::

      (2 a - 5) ^ 2&= 4 (a ^ 2 - 5 a + 5) + 5 \\
      &\le 4 \cdot -1 + 5 \\
      &= 1^2,

   so :math:`-1\le 2a-5\le 1`.  Therefore :math:`2 \cdot 2 \le 2a`, so :math:`2 \le a`, and similarly
   :math:`2a  ≤ 2 \cdot 3`, so :math:`a \le 3`.  Since :math:`2\le a\le 3`, :math:`a` is 2 or 3.

   Conversely, if :math:`a=2` then

   .. math::

      a^2-5a+5 &= 2^2-5\cdot 2+5  \\
      &\le -1,

   and if :math:`a=3` then

   .. math::

      a^2-5a+5 &= 3^2-5\cdot 3+5  \\
      &\le -1.

.. code-block:: lean

   example {a : ℤ} : a ^ 2 - 5 * a + 5 ≤ -1 ↔ a = 2 ∨ a = 3 := by
     sorry

Example
~~~~~~~

Some library lemmas have the form of an "if and only if".  This is convenient because they take
the place of two ordinary lemmas, one for each direction.

.. admonition:: Problem

   Let :math:`n` be an integer and suppose :math:`n ^ 2 - 10 n + 24 = 0`.  Show that :math:`n` is
   even.

.. admonition:: Solution

   We have

   .. math::

      (n-4)(n-6)&= n^2-10n+24\\
      &= 0,

   so either :math:`n-4=0` or :math:`n-6=0`.  If the former, then :math:`n=2\cdot 2` so :math:`n` is
   even; if the latter, then :math:`n=2\cdot 3` so :math:`n` is even.

In this problem we need to transform the fact :math:`(n-4)(n-6)=0` into the fact that
":math:`n-4=0` or :math:`n-6=0`."  Previously (like in :numref:`Example %s <solve_quadratic>`), we
would have done this in Lean by inserting this fact directly into the lemma

.. code-block:: lean

   theorem eq_zero_or_eq_zero_of_mul_eq_zero {a b : ℤ} (h : a * b = 0) : a = 0 ∨ b = 0 :=

resulting in a proof setup like this:

.. code-block:: lean

   example {n : ℤ} (hn : n ^ 2 - 10 * n + 24 = 0) : Even n := by
     have hn1 :=
       calc (n - 4) * (n - 6) = n ^ 2 - 10 * n + 24 := by ring
         _ = 0 := hn
     have hn2 := eq_zero_or_eq_zero_of_mul_eq_zero hn1
     sorry

(Exercise: finish off the proof.)

But there is also a library lemma in ``↔`` form, which combines ``eq_zero_or_eq_zero_of_mul_eq_zero``
with the *converse* (other direction) of that statement:

.. code-block:: lean

   theorem mul_eq_zero {a b : ℤ} : a * b = 0 ↔ a = 0 ∨ b = 0 :=

We can use an ``↔`` lemma in Lean with the ``rw`` tactic; it converts a hypothesis (or the goal) in
the form of the left-hand side of the ``↔`` to one with the form of the right-hand side.

.. code-block:: lean

   example {n : ℤ} (hn : n ^ 2 - 10 * n + 24 = 0) : Even n := by
     have hn1 :=
       calc (n - 4) * (n - 6) = n ^ 2 - 10 * n + 24 := by ring
         _ = 0 := hn
     rw [mul_eq_zero] at hn1 -- `hn1 : n - 4 = 0 ∨ n - 6 = 0`
     sorry

Example
~~~~~~~

Above, in :numref:`Example %s <odd_iff_modeq>`, we proved that an integer is odd if and only if it
is congruent to 1 modulo 2, recording this under the name ``Int.odd_iff_modEq``.  This is now also
a convenient "if and only if" library lemma which we can use to  solve problems about parity using
modulo arithmetic.  As an example, let's re-do the problem from
:numref:`Example %s <typical_parity>`.

.. admonition:: Problem

   Prove that if the integers :math:`x` and :math:`y` are odd, then :math:`x+y+1` is odd.

.. admonition:: Solution

   We will prove that if :math:`x\equiv 1 \mod 2` and :math:`y\equiv 1 \mod 2` then
   :math:`x+y+1\equiv 1 \mod 2`.  Indeed,

   .. math::

      x + y + 1 &\equiv 1 + 1 + 1 \mod 2\\
      &= 2 \cdot 1 + 1\\
      &\equiv 1\mod 2.

.. code-block:: lean

   example {x y : ℤ} (hx : Odd x) (hy : Odd y) : Odd (x + y + 1) := by
     rw [Int.odd_iff_modEq] at *
     calc x + y + 1 ≡ 1 + 1 + 1 [ZMOD 2] := by rel [hx, hy]
       _ = 2 * 1 + 1 := by ring
       _ ≡ 1 [ZMOD 2] := by extra

.. _even_or_odd_proof:

Example
~~~~~~~

Another way we can use the characterization of parity in terms of modular arithmetic is to
prove the theorem from :numref:`Example %s <even_or_odd>` whose proof we skipped.

.. admonition:: Theorem

   Every integer is either even or odd.

.. admonition:: Proof

   Let :math:`n` be an integer.  We do a case division according to the residue of :math:`n`
   modulo 2.

   If :math:`n\equiv 0\mod 2`, then :math:`n` is even, and we are done.

   If :math:`n\equiv 0\mod 2`, then :math:`n` is odd, and we are done.

Write this in Lean using the lemmas ``Int.odd_iff_modEq`` and ``Int.even_iff_modEq`` from
:numref:`Example %s <odd_iff_modeq>` and :numref:`Example %s <even_iff_modeq>`, together with the
tactic ``mod_cases``.  I have written the beginning.

.. code-block:: lean

   example (n : ℤ) : Even n ∨ Odd n := by
     mod_cases hn : n % 2
     · left
       rw [Int.even_iff_modEq]
       apply hn
     · sorry

Exercises
~~~~~~~~~

1. Let :math:`x` be a real number.  Show that :math:`2x-1=11` if and only if :math:`x=6`.

   .. code-block:: lean

      example {x : ℝ} : 2 * x - 1 = 11 ↔ x = 6 := by
        sorry

2. Let :math:`n` be an integer. Show that 63 is a factor of :math:`n` if and only if both 7 and 9
   are.

   .. code-block:: lean

      example {n : ℤ} : 63 ∣ n ↔ 7 ∣ n ∧ 9 ∣ n := by
        sorry

3. Let :math:`a` and :math:`n` be integers. Show that :math:`a` is a multiple of :math:`n` if and
   only if :math:`a \equiv 0 \mod n`.

   .. code-block:: lean

      theorem dvd_iff_modEq {a n : ℤ} : n ∣ a ↔ a ≡ 0 [ZMOD n] := by
        sorry

4. Let :math:`a` and :math:`b` be integers and suppose that :math:`a \mid b`.  Show that
   :math:`a \mid 2b^3-b^2+3b`.

   Note that this appeared already as an exercise in :numref:`Section %s <divisibility>`.  But now,
   using the lemma ``Int.dvd_iff_modEq`` proved in the previous exercise, this kind of problem is
   much easier.

   .. code-block:: lean

      example {a b : ℤ} (hab : a ∣ b) : a ∣ 2 * b ^ 3 - b ^ 2 + 3 * b := by
        sorry

5. Let :math:`k` be a natural number.  Show that :math:`k^2 \le 6`, if and only if :math:`k` is 0, 1
   or 2.

   .. code-block:: lean

      example {k : ℕ} : k ^ 2 ≤ 6 ↔ k = 0 ∨ k = 1 ∨ k = 2 := by
        sorry
