.. _divisibility:

Divisibility
------------

Example
~~~~~~~

Another mathematical definition you may have seen before is the definition of divisibility.

.. admonition:: Definition

   A natural number :math:`b` *is divisible by* another natural number :math:`a`, if there exists
   a natural number :math:`c`, such that :math:`b=ac`.

For example,

.. admonition:: Problem

   Show that the natural number 88 is divisible by 11.

.. admonition:: Solution

   :math:`88 = 11 \cdot 8`.

Divisibility is a very important concept, and there are several different names for it.  All the
following mean the same thing:

* :math:`b` *is divisible by* :math:`a`
* :math:`b` *is a multiple of* :math:`a`
* :math:`a` *is a divisor of* :math:`b`
* :math:`a` *is a factor of* :math:`b`
* :math:`a` *divides* :math:`b`

We will most frequently use the last of these, ":math:`a` *divides* :math:`b`," since it's the most
compact.  There is also a standard notation, :math:`a \mid b`, which we will also use frequently.

In Lean, the definition of divisibility is already in the library,
together with many theorems about it.  We will typically work with this definition in Lean using
the notation, ``∣``, which you can type in Lean as ``\|`` or ``\mid``.  (In general, hover over a
symbol in VSCode with your mouse to find out how to type it.)  Warning: this is different from the
visually similar symbol ``|`` which appears on your keyboard and which we use in ``obtain``
statements.

As in :numref:`Section %s <parity>` with ``dsimp [Odd]``, it is possible to unfold the definition of
divisibility in the middle of a Lean proof to remind yourself of what it means in the current
context.  You can write either ``dsimp [Dvd.dvd]`` (this being the text name of the Lean notation
:math:`\mid` for divisibility) or ``dsimp [(· ∣ ·)]`` -- unfortunately ``dsimp [∣]`` without the
dots and parentheses does not work. As in the :numref:`Section %s <parity>` examples, this unfolding
is optional -- the proof still works without it.

.. code-block:: lean

   example : (11 : ℕ) ∣ 88 := by
     dsimp [(· ∣ ·)]
     use 8
     numbers

Example
~~~~~~~

Another feature of this definition is that, although we stated it above for natural numbers, we
will also often want to consider divisibility of integers.  Here is the corresponding definition for
integers:

.. admonition:: Definition

   An integer :math:`b` *is divisible by* another integer :math:`a`, if there exists an integer
   :math:`c`, such that :math:`b=ac`.

We also use all the same variant terminology and the same notation :math:`a \mid b` for integer
divisibility.

.. admonition:: Problem

   Show that the integer 6 is divisible by -2.

.. admonition:: Solution

   :math:`6 = -2 \cdot -3`.

.. code-block:: lean

   example : (-2 : ℤ) ∣ 6 := by
     sorry

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`a` and :math:`b` be integers and suppose that :math:`a \mid b`.  Show that
   :math:`a \mid b^2+2b`.

.. admonition:: Solution

   Since :math:`a \mid b`, there exists an integer :math:`k` such that :math:`b=ak`.  Then

   .. math::

      b ^ 2 + 2 b &= (a k) ^ 2 + 2 (a k) \\
      & = a (k (a k + 2)).

   So :math:`a \mid b^2+2b`.

.. code-block:: lean

   example {a b : ℤ} (hab : a ∣ b) : a ∣ b ^ 2 + 2 * b := by
     obtain ⟨k, hk⟩ := hab
     use k * (a * k + 2)
     calc
       b ^ 2 + 2 * b = (a * k) ^ 2 + 2 * (a * k) := by rw [hk]
       _ = a * (k * (a * k + 2)) := by ring

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`a`, :math:`b` and :math:`c` be natural numbers and suppose that :math:`a \mid b` and
   :math:`b ^2\mid c`.  Show that :math:`a^2 \mid c`.

.. admonition:: Solution

   Since :math:`a \mid b`, there exists a natural number :math:`x` such that :math:`b=ax`.
   Since :math:`b^2 \mid c`, there exists a natural number :math:`y` such that :math:`c=b^2y`.  Then

   .. math::

      c &= b ^ 2 y \\
      & = (a x) ^ 2 y\\
      & = a ^ 2 (x ^ 2 y).

   So :math:`a ^2 \mid c`.

Translate this solution into Lean.
As usual, if you wish, you can use the command ``dsimp [(· ∣ ·)] at *`` to unfold :math:`\mid` to
its definition everywhere in the goal state, though this will have no effect on the correctness of
the proof.

.. code-block:: lean

   example {a b c : ℕ} (hab : a ∣ b) (hbc : b ^ 2 ∣ c) : a ^ 2 ∣ c := by
     sorry

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`x`, :math:`y` and :math:`z` be natural numbers and suppose that :math:`xy \mid z`.
   Show that :math:`x \mid z`.

.. admonition:: Solution

   Since :math:`xy \mid z`, there exists a natural number :math:`t` such that :math:`z=(xy)t`.  Then

   .. math::

      z &= (xy)t \\
      & = x(yt).

   So :math:`x \mid z`.

.. code-block:: lean

   example {x y z : ℕ} (h : x * y ∣ z) : x ∣ z := by
     sorry

.. _not_divisible:

Example
~~~~~~~

You might wonder how to show that a number is *not* divisible by another number.  A convenient test
here is a theorem which we will prove later in the book, in
:numref:`Example %s <not_divisible_proof>`: if an integer :math:`a` is strictly between two
consecutive multiples of an integer :math:`b`, then it is not a multiple of
:math:`b`.  More formally, if there exists an integer :math:`q` such that
:math:`bq<a<b(q + 1)`, then :math:`a` is not a multiple of :math:`b`.  Here is an
example applying this test:

.. admonition:: Problem

   Show that 12 is not divisible by 5.

.. admonition:: Solution

   :math:`5 \cdot 2 < 12 < 5 \cdot (2 + 1)`.

In Lean, this test is available as the lemma ``Int.not_dvd_of_exists_lt_and_lt``:

.. code-block:: lean

   lemma Int.not_dvd_of_exists_lt_and_lt (a b : ℤ)
     (h : ∃ q, b * q < a ∧ a < b * (q + 1)) :
     ¬b ∣ a :=

And here is the same solution written up in Lean.

.. code-block:: lean

   example : ¬(5 : ℤ) ∣ 12 := by
     apply Int.not_dvd_of_exists_lt_and_lt
     use 2
     constructor
     · numbers -- show `5 * 2 < 12`
     · numbers -- show `12 < 5 * (2 + 1)`

.. _dvd_bd_1:

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`a` and :math:`b` be natural numbers, with :math:`b` positive, and suppose that
   :math:`a` divides :math:`b`.  Show that :math:`a \le b`.

.. admonition:: Solution

   Since :math:`a \mid b`, there exists a natural number :math:`k` such that :math:`b=ak`.

   We first note that

   .. math::

      0 < b =ak

   so :math:`0<k`. Thus in fact :math:`1 \le k`.

   Now, we have

   .. math::

      a &= a \cdot 1 \\
      &\le a k \\
      &= b.

.. code-block:: lean

   example {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) : a ≤ b := by
     obtain ⟨k, hk⟩ := hab
     have H1 :=
       calc
         0 < b := hb
         _ = a * k := hk
     cancel a at H1
     have H : 1 ≤ k := H1
     calc
       a = a * 1 := by ring
       _ ≤ a * k := by rel [H]
       _ = b := by rw [hk]

This lemma is available in the main Lean library under the name ``Nat.le_of_dvd``.

.. _dvd_bd_2:

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`a` and :math:`b` be natural numbers, with :math:`b` positive, and suppose that
   :math:`a` divides :math:`b`.  Show that :math:`a` is positive.

.. admonition:: Solution

   Since :math:`a \mid b`, there exists a natural number :math:`k` such that :math:`b=ak`.

   We have

   .. math::

      0 < b = a k,

   so :math:`0<a`.

.. code-block:: lean

   example {a b : ℕ} (hab : a ∣ b) (hb : 0 < b) : 0 < a := by
     sorry

This lemma is also available in the main Lean library, under the name ``Nat.pos_of_dvd_of_pos``.

Exercises
~~~~~~~~~

1. Show that 0 is divisible by every integer :math:`t`.

   .. code-block:: lean

      example (t : ℤ) : t ∣ 0 := by
        sorry

2. Show that -10 is not divisible by 3.

   .. code-block:: lean

      example : ¬(3 : ℤ) ∣ -10 := by
        sorry

3. Let :math:`x` and :math:`y` be integers and suppose that :math:`x \mid y`.  Show that
   :math:`x \mid 3y-4y^2`.

   .. code-block:: lean

      example {x y : ℤ} (h : x ∣ y) : x ∣ 3 * y - 4 * y ^ 2 := by
        sorry

4. Let :math:`m` and :math:`n` be integers and suppose that :math:`m \mid n`.  Show that
   :math:`m \mid 2n^3+n`.

   .. code-block:: lean

      example {m n : ℤ} (h : m ∣ n) : m ∣ 2 * n ^ 3 + n := by
        sorry

5. Let :math:`a` and :math:`b` be integers and suppose that :math:`a \mid b`.  Show that
   :math:`a \mid 2b^3-b^2+3b`.

   .. code-block:: lean

      example {a b : ℤ} (hab : a ∣ b) : a ∣ 2 * b ^ 3 - b ^ 2 + 3 * b := by
        sorry

6. Let :math:`k`, :math:`l` and :math:`m` be integers and suppose that :math:`k` divides :math:`l`
   and :math:`l^3` divides :math:`m`.  Show that :math:`k^3` divides :math:`m`.

   .. code-block:: lean

      example {k l m : ℤ} (h1 : k ∣ l) (h2 : l ^ 3 ∣ m) : k ^ 3 ∣ m := by
        sorry

7. Let :math:`p`, :math:`q` and :math:`r` be integers and suppose that :math:`p^3` divides :math:`q`
   and :math:`q^2` divides :math:`r`.  Show that :math:`p^6` divides :math:`r`.

   .. code-block:: lean

      example {p q r : ℤ} (hpq : p ^ 3 ∣ q) (hqr : q ^ 2 ∣ r) : p ^ 6 ∣ r := by
        sorry

8. Show that there exists a natural number :math:`n>0`, such that :math:`9` is a factor of
   :math:`2^n-1`.

   .. code-block:: lean

      example : ∃ n : ℕ, 0 < n ∧ 9 ∣ 2 ^ n - 1 := by
        sorry

9. Show that there exists integers :math:`a` and :math:`b`, with :math:`0<b<a`, such that
   :math:`a-b \mid a+b`.

   .. code-block:: lean

      example : ∃ a b : ℤ, 0 < b ∧ b < a ∧ a - b ∣ a + b := by
        sorry
